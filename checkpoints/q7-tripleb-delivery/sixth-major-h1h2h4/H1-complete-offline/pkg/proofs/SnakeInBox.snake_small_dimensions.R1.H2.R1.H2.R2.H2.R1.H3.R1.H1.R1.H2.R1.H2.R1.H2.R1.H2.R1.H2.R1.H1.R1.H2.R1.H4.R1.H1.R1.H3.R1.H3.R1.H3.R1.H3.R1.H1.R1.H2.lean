import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235462855)) (.fork (leaf 0xe21a433865) (leaf 0x131832))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1ec3985b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x107151) (leaf 0xd0d9a244)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb0d5a2b2)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14685c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe95cb252)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1c23646b899)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x110619268))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2c4568a5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e634c59873)) (.fork (leaf 0x1922a444809) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12689c)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d2394628a5)) (.fork (leaf 0xea1cc32855) (leaf 0x13c848))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11e80c)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2102202402803004)) (.fork (leaf 0x17627c4d893) (leaf 0x14b866))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xf8dea25a)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b235c63897)) (.fork (leaf 0x1d21e434865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722a452889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd7da8248)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61ec39853) (leaf 0x13a844))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xb8d6a236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf0dda256)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be36c6589b)) (.fork (leaf 0xe21bc3384f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x10413f) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e2444788b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe3dc024e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee39c53867)) (.fork (leaf 0xee1cc33837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x120810)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xff5f725e)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a433829) (leaf 0x10760740c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x102a03) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd45a1246)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61dc39833) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x102145) (leaf 0xb4d62234)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xed5d3254)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23646a8c9)) (.fork (leaf 0xda1ac3282d) (leaf 0x13583a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19a2444688b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d239c71867)) (.fork (leaf 0xea1942a835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x11f80e)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x14620c11803)) (.fork (leaf 0x17a2744d895) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xfbdf03de)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf61bc35863) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xf61cc35863)) (.fork (leaf 0x15e2b45588b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14624c41803) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdbdb024a)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da39471865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbdd742e6)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x7)) (.fork (leaf 0x1722644a889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf4de2258)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1b235c6a8d3)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1a224447889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5388)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e43b869) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x121892)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x4207c0e81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x1025fd260)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea35462855)) (.fork (leaf 0x1d21a433865) (leaf 0x105e04406))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23a472869)) (.fork (leaf 0xf61cc3585b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd259d338)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11de34270))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xb2d5e2ba)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2744a893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xeb5cf252)) (leaf 0x10d1c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f23646b899)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2b45288d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15623c45883) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdfdb824c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca31452865)) (.fork (leaf 0x1ea1d439835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc357f2fc)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xfadee25c)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 16 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xde1b43582b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xda1ac32863)) (.fork (leaf 0x1d22e454889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x2023c4778e9)) (.fork (leaf 0x2022043c841) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd9dac248)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x125643484))) (.fork (.fork (leaf 0x104147) (leaf 0xbbd702de)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x2023fc60881)) (.fork (leaf 0x13225c4a889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12c828)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ba354668c5)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x10d18f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x128820)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x106a0b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xcad8e240)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x13a2540e815)) (.fork (leaf 0x1c629451883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1005f93f0)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1b235c69897)) (.fork (leaf 0xe21a432829) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xea1942a845)) (.fork (leaf 0x1622a453889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da394668ad)) (.fork (leaf 0x1021f43d83d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd5da4346)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61dc39833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb6d66234)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x10ea1b)) (.fork (leaf 0x115195) (leaf 0x148860))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xeedd63aa)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be3746d89b)) (.fork (leaf 0xfa1b43282d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2744888d) (leaf 0x144858))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe2dbe24e)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee39c71867)) (.fork (leaf 0xf21dc39837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc758723e)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x15222414809)) (.fork (leaf 0x17a2744a81d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12f82e)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61ac3182b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762bc558a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15224444809) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdcdb224a)) (leaf 0x10e1bd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca38c52865)) (.fork (leaf 0xf21d439835) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbfd782ee)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x6a054)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12d8aa)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c436851) (leaf 0x1378be))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1a22c448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x10615d) (leaf 0xe7dc8250)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e434839) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xced96242)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1035ff260)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea3646a855)) (.fork (leaf 0xd219c32849) (leaf 0x105603262))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd1d9c244)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x138840))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb1d5c2b6)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xea5cd252)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2c45688d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13623445883) (leaf 0x143856))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdf5b724c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea39462865)) (.fork (leaf 0x1ea1d439865) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc2d7e23c)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2402803004003004)) (.fork (leaf 0x17627c4d88b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd219422825) (leaf 0x12e82c)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1d21a432829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x20238440861)) (.fork (leaf 0x1722c454889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de39c5786f)) (.fork (leaf 0x1021fc3783f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd8daa248)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x124e42274))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xb9d6c236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023fc778df)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x149862))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf1ddc256)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xde1ac3384f) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x17e2ec5b8b3)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15e27c4788b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe45c124e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc9d8c240)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e821) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xffdf825e)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 14 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21a433829) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x104a07) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x101153) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xee1cc29833) (leaf 0x1398c2))) (.fork (.fork (leaf 0x105145) (leaf 0xb5d64234)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xee5d5254)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1b43582d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12789e)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de39c718c7)) (.fork (leaf 0x1ea1d432835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xc658523e)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816010) (leaf 0x12222408809)) (.fork (leaf 0x17a2844e81d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfcdf225c)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 32, 8, 56, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61bc3582b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023e440879)) (.fork (leaf 0x1762b45588b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x18628c41803) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdc5b124a)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11d88a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x5602c)) (.fork (leaf 0x1b22e44c889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf5de4258)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x108a0f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc6a8d3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1181f5)) (.fork (leaf 0x1a224446889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xe75c7250)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e43b839) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xcdd94242)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x102dfe260)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a433829) (leaf 0x106e06262))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239454869)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x123816)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61d439833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x11a804)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1aa25449815) (leaf 0x14785e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x12a8a4)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21b43582d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2b44682d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19626c45883) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe05b924c)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de3a4738e3)) (.fork (leaf 0xf21d42a835) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc4581300)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11620c05803)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xda19422825) (leaf 0xfb5ef3dc)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf61b43582b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xde1ac33863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023c4768b1)) (.fork (leaf 0x14622c41803) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12589a)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x126645274))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbcd722e2)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x5)) (.fork (leaf 0x1722644b889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf3de0258)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xde1ac2782f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14224447889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe5dc4250)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10a177) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc214427849) (leaf 0xcbd9031e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c629c51883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1308b0)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21a432849) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xde1ac2784b)) (.fork (leaf 0x1d22a453889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021fc3d877) (leaf 0x141852))) (.fork (.fork (leaf 0xba15429845) (leaf 0x124818)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61ec39863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb7d68236)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12b8a6)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ba36c6589b)) (.fork (leaf 0xe21bc3584f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x17e2ec578ab)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe35bf24e)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce38c53867)) (.fork (leaf 0xfe1dc39867) (leaf 0x13e84c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfedf625e)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3345688d)) (.fork (leaf 0x1762bc5582b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e638c69873)) (.fork (leaf 0x15226444809) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdd5b324a)) (leaf 0x1171bd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xfa1d439855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc0d7a2f2)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7506a)) (.fork (leaf 0x1b62744d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf7de825a)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021c434831) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13625449883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x129822)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e23a473869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x122814)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xda19416825)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x103e00260)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21a433865) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xde19c17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd159b244)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee1d439853) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb155b2b4)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16a2644a893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe9dcc252)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1c23646b859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x110619430))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622b45288d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11e23445883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdedb624c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xea1cc32835) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11e88c)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x610a212422843084)) (.fork (leaf 0x1b627c4d893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xf95eb25a)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d21a432849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d22a452889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd85a9248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xb956b236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf15db256)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1bc35867) (leaf 0x115623444))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ea3cc5a8b3)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe3dc037e)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ce31c53867)) (.fork (leaf 0xfe1dc33837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xff5f73ec)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x1328b4))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10317b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x139842))) (.fork (.fork (leaf 0x103145) (leaf 0xb5563234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xeddd4254)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235464859)) (.fork (leaf 0x1da1b435865) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da394568a5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19a2744688b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe0dba372)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ea1d432855) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x11f88e)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x18620c21803)) (.fork (leaf 0x17a2744d81d) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xfc5f13e0)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 13 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xde1ac3182b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023c440871)) (.fork (leaf 0x1762b4558a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3d479873)) (.fork (leaf 0x18624c41803) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdbdb035e)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea39471865)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b846))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11d80a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x87)) (.fork (leaf 0x1b22644a889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf55e3258)) (leaf 0x1da374668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xde19c2782f) (leaf 0x118629450))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ba36c6a8d3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x16224446889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe6dc6250)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43b859) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc214427811) (leaf 0xcd593242)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1025fd3f8)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21a433849) (leaf 0x106605262))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239464869)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd2d9e33a)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61d439853) (leaf 0x11e635270))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb355f2bc)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1aa2d44a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12a824)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23646b859)) (.fork (leaf 0xe21b435865) (leaf 0x11161b434))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19623c45883) (leaf 0x144e82502))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21d432835) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xc3d802fe)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b62ec4d893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xfb5ef25c)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf61b43584b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xea1cc32863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023c4778d1)) (.fork (leaf 0x12622c41803) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12581a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x125e44274))) (.fork (.fork (leaf 0x107147) (leaf 0xbc5712e0)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023c460881)) (.fork (leaf 0x1422644b889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe619431823) (leaf 0x12c8a8)) (leaf 0x1da334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3946a8c5)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12223c46889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1288a0)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x108177) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcb58f240)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xea1541a815)) (.fork (leaf 0x15629c51883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x130830)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d21c434865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xde19c27847)) (.fork (leaf 0x1722a453889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3945686d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x116a2b)) (.fork (leaf 0xf61cc31853) (leaf 0x12263d272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11b806)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ae2644b893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12b826)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1be3746d85b)) (.fork (leaf 0xe21bc35867) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2b44888d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe2dbe37a)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21dc33837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xc758730c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x19222424809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xfe5f525e)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61ac2582b) (leaf 0x134838))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762bc5588b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19224444809) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdcdb2362)) (leaf 0x1161bd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfa1d439865) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc05792f0)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x73066)) (.fork (leaf 0x1762744d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xea19431845) (leaf 0xf75e725a)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c434851) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1d239c728e3)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x12e25449883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x10815d) (leaf 0xe7dc838e)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e42c839) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcf597242)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1035ff3fc)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b23544a855)) (.fork (leaf 0xd219c32829) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x140850))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd1d9c336)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61d439853) (leaf 0x1388c0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb255d2b8)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2744a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xeadce252)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1b235c64859)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1da2f4588ad) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13623c45883) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea39452865)) (.fork (leaf 0xea1cc2a835) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc357f23c)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x640a813024043084)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x12e8ac)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 16 6 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be35c63897)) (.fork (leaf 0xf61bc3686b) (leaf 0x133836))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xd219c32863)) (.fork (leaf 0x1d22c454889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023c4778ed)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd95ab248)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x125643274))) (.fork (.fork (leaf 0x101147) (leaf 0xba56d236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf25dd256)) (leaf 0x1da344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b634c6589b)) (.fork (leaf 0xde1ac3382f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe45c1380)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x104177) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xba1540e815)) (.fork (leaf 0x14e29451883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xffdf83ee)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21a432849) (leaf 0x10960b264))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x20230440841)) (.fork (leaf 0x16e2bc53827) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021f43d85d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1e61dc39853) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb6565234)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10e195) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xee5d53a8)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b23544c859)) (.fork (leaf 0xe21b43282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19a2344580d) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe25bd24e)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1de39c71867)) (.fork (leaf 0xf21dc39867) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc6d8623e)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1322240c809)) (.fork (leaf 0x13a2544681d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfcdf23e2)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde1ac2582b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023f44087d)) (.fork (leaf 0x1762b45582b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13224444809) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdc5b1360)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca38c62865)) (.fork (leaf 0xf21d439865) (leaf 0x128649276))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbf57723a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x6704e)) (.fork (leaf 0x17627c4e89b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12d82a)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c436869) (leaf 0x13783e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16228448889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x10215d) (leaf 0xe75c738c)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e434859) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xce595242)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x102dfe3fa)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21a433849) (leaf 0x107607262))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x720dc1a833)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x10117b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x123896)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba3546685d)) (.fork (leaf 0xf61dc39853) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xb4561234)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1aa2744c895) (leaf 0x1478de))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xecdd2254)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1b435865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1da2f45682d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe05b9370)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d239c718c7)) (.fork (leaf 0xfa1d432835) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc4d82302)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12620c09803)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xfbdf025c)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xda1ac2582b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xee1cc33863)) (.fork (leaf 0x1762bc568ab) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023c4748d1)) (.fork (leaf 0x18622c41803) (leaf 0x142854))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdb5af24a)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d239471865)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbd5732e4)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x85)) (.fork (leaf 0x1b22644b889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xf45e1258)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1de1bc3584f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ba36c668cb)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16224447889) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe65c5250)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021e43b875) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe214427849) (leaf 0x121812)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c62cc51883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x101dfc260)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be3646b897)) (.fork (leaf 0xf21a432829) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622a452889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3345686d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x124898)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf61cc29833) (leaf 0x12363f272))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb8569236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf05d9256)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xe21bc3582f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1722dc5a8b3)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2b44680d) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe35bf37c)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de39c63867)) (.fork (leaf 0xfe1dc39837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc8589310)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1be27c4781f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfedf63ea)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 18 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2b45582d) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e638c59873)) (.fork (leaf 0x19226444809) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdd5b3364)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3a472865)) (.fork (leaf 0xfa1d439835) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc157b2f4)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x79072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xf85e925a)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021c428831) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a625449883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1298a2)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a473869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x104151) (leaf 0x122894)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x103e003fe)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdb61b689be89f738ec0cb8e3c843f390c0cc8e44843b084459d821f09ca06e458b4211843a13ec277821089f7139458a44ef95fa024457f44ed936a2edc31b8bb889d726dc65a8cb30541139e61d82411879139658685a7161d0cb630a87430659134e0c48172899b156432d44cb8f761f042ad815702e9132633581410cdd12be25789be897b19544da44bb80a60b7a25cc95b1142252a246c72f1369122e2668489845207da242c1db00f9120e202840702e50ede1dc83b702dd11fe4db82e513c60ba223ec7c70fa205d2239c9bd059626da238c9b9102229ac4094461844e05ca22ec85310ae05d222dc1f513ca07e2229c4531379016602c89b688b305d40c682a288af1ab435584558f4205c21b6ce191c360db44b089b888a32134423817485c70b8c4db444d97e2301a115cc3b045630f2220c76b102510ee3b88174886f20cc522882c886b18bc38c4433937a0eb423283f0886320544dc434387420d0a214c833148e20c2213c60f0db510662fc85f0881326f421e8a2908810fc621e89bc87d7380c0c98e0487c7374c6ea8901120605d21edc1750ee220521eac89505a90f2e4f680fe877b34ac6a043bb9b3206446cd43959c4a0e521cfca2109610e5e1d084aa86c30d84717439586c238b219dc33b13710e062598a1109510df64df84e106850d664c4835886770ce450c833a86f7374c2048dd486db38642698e1a86c338a40ca8e2a86b3185436d4351936a194c52c8650868726fc0ee834285530aa44dc4343898612c21a0c7490e250cb6357897f0db50b9e4db82e714360b8a173c2e7136d0c0625689be82c320a40b0882e85bb184c0b842d98f0220a216ac83114da20ba169c8ab115a05c215bc3ad0567138425442af9122224c4e542a7906e0a9a155c30d061e05ba154c29910220a9e41d8174854b19d452b866e854704240858172853326e4406816310210a16185830902dd0a0e7258e5a837b06f464f4279837a3272138c1bd193509be0de8c9884db06f464b41a5834a2ed2135c1a5176509a60d28bb084cf06945d74265834a2eb20dbc1b7174d094e0db8ba484a306dc5d1424b836e2e82124c1b7173d06ee0dd8b88848f06ec5c3424583762e12118c1bb170508be0dd8b80845b06745bc421f839e2c9a10ec1cf1649086e0e78b228433073c5904211824e2c12103c1c915e908160e48af283ff072c57341ef83962b920e8cad703a206d456441ed83a22b120e9c60b0ce5073633b85fd0cb106f66498185192906ee5be818316fd06de5cd8617173906965d4818b1755067e5b58b6913ee2d020cecb2d033a06e40e78b65033e2c5c5938b39033a073c0938b65033e2d9c5a68b4f16822cd459281d31629067e5aa8b0d13de2c3a0cec1ed03de066e0e78b2903722c6c0e68b0b03922bec0de819f034a06dc0dd819d0336396472b8a8a8337066c54c419d833a2a9a0ddc1bb156106de0db8abe834b0694567419f833e2b7a0dec1bd15d907be59e8b2c83db073c0dc812716a22d4c5a08b2d03d32ce45938b1903a72c1457e89e915fd07460e88ab302ee2ad20e8c1a3156d073e58e8189163d06e609381cd1611049e0e781d1037206d40d18ad915b62b4c5638ac915862adc0938ab483a3072c57441cf83922bda0e6c1cd039606f457541cd83922be20e5cae1030e2b8a0e4caef02fa2bc20dec19f03722b720cfc1a5033e2b320d2c1b7034a2af20dbc1bb036e2aba0ddc1bb037a395c72a8a88837b066c54b41bb833a2a920dcc19f036a2b2a0cfc1a5033e2aea0d2c1b7034a2ab20dbc1b7037239547298a868373066c54a41b7833a2a8a0dac19f03462ae20cfc1a5033e2aaa0d2c1a5036a394c7288a84836b066c54941a5833a2a820d1c19f1552068c0d28e4f1c9a2a020d2c19b151d068e0ce8a9c833f067c0d18e511c9e2a0a0d1c19b1521067e54f819d93622a6a0cdc9ad151906660048a390015065e0048a37001506560048a350015064e0048a33001506460048a250015063e0048a170015063600289db000d062e00289d9000d062600289d7000d061e00289d5000d061600089d30005060e00089d1000505f600089cf000505de00089cd000505d64d989af138d05ce4d889ad138905c64d789b3138505be4d689b1138105b64d2800a82d324ac00541658f32001a0b1c795000d05863c7800682b71e3400341578f16001a0aac629000d051e30e80068287186c00341418c32001a09ec5ef000504e62da8006826f16c400341338b5e001a098c5ad000d04be2d48006824f150c0014107800e150400240ef800e14fc00240ed800e14f400240eb800e14ec00240cd800e14e400240c3800e14dc00240c1800614d400040b5800614cc00040b3800614bc00040b1800614b400040af800614ac00040ad856e0012055c2b30009029e1578004814709a400440a182d2001204fc165000902560b1800480f3049c0004073816a0012035c0b10009018e057800480c302b400240438156001201ec0a7000900ee05180048073018c002403380660002018c031000100be0178000805700ac000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005600080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x26e415482a70b220f6a353c2a702ea1dc42d846a5898e12aa351c1710c7214f231dc70f14b61c5231cc63b0c7205c2350c6350c6605c234fc5550a791a76319841886e726fc26381e1095d0b3e1b9888f13710b3616682cf02dd1a6631787230e2d1a4e07289e701bd13be6d48d8509dd1a3e6af8d708d1b34d46a4468b9a1a348a30dcce119ed17be6708cfc84db09b428a45eb988231522f2cc4118b5178e60b8c2a8bbb305c61844c5898a301a2edcbcb17c517661178bdc8bab2f2c5ee45d38ba217bc6b945d18ba217ac6b045d18a9617946a5454b8a96178c69b454b89d6177469244eb84de176c687426f831e152c67c418f89d6092c137818f195113ae2758ce28497171c12585d918d9171e2e285d518ad171627d85d3188513ee27685d1185913b627685c7183113b626285c51811131613284ed17e50996117826517bd08be124822f1799075e00c81d683a3074430d41ef83a22d640f784fb16e109260e88249098a2d6a1b6c3eb06d91a262fa836c8bf70fac2fd46858bea17ea341cdd11bc11a066e78de08ce337446ef466f9b9e377a336cdaf1b7d19a66d78dbc8ccb35f429246639aae35b2330cd551ad919766ab8d6a8cb335546b5464f9a56350a326cd031a35191e6828d1a8c7f148c67641bd98c206f2315cc63037918a661c8c4c8c4f30dc62646239872313a30ecc0f184506760ce8bfe8c372d6412441d18c360744599461b965e2d1a10fce33043d1866718821e8c1738cc71b452d9c6238da10dc21b17cd067610d819d17d108c61188bce8437182c299826b04a6086c2968b968c1708c45e9460384622f4210fce35043d0d86713836086db385c1b645fb9c2a0db22b4ce130ad117de708856887d737b41f545f59bd60faa2e0cde70b8516f66f285c08a4b362c2de45019b1214921ddcd87077614046c943bb8776367a2f7cd5d0bd7351c2f2cd330bc734842eecd0b0bb733d42a5c4eb19bd148e65784e484f332b413c4271995609c228acca704dd13ae0c785150a4632942758cb68a47148c66245158a2a334a0decc750379099e638826684a331bc128426d98d6092a0c7c5d904da063c634854b18f5063e0c78c888bb3314c2eacc3f0ba730a42e8cc150b8f30142e2cbef09db2f6c132c22f179109265b781ee845f13ec276826504922e3c5b6822e89db13b45dd44fb96ae13165978b4283db2b0c0f64283958207b210fc283043e13ec720421f843e3922141c283098a13ec71f44c5843e391a1f5c3eb1c0213146fb43eb87d6382a2e1c5c31bfe13146fa45c387d638222e0c5c11bfa13146f945c187d6381a2dec5bd0a02365a2dec3bb1b45149629285011b2914961dd8da089df13bc2808d9089df0eec6ce44e589ca13bc2758cbe89df148c66644e58a2a336a13cc27909ca13ac65e44e58a46332a13cc51519b109c6138827909d632ea13cc523199109c628a8cd684df09bc13884eb197109c62918cc684df145466a41bd837a09bc2a58c8284df063c648426784f2099c2a58c8084cf063c647425184e209442a58c7e84a3063c646424b84de092c2a58c7c8497063c6454231840a09a410d821997260942102c4ed177d07be0f78267049608c45c841ef89da2ef20f6c21909ca13bc10281ef03da14922ddcdf908de37ea1c4c389136d12160be8099090916e63a4870e899b26d433d84cc8b6f05f405c809900f910660c18418897312e44df41cd839a26d215bc2b7137d12b64df84b1144612b21e5c3cb020502de0c480b68b6b12c44df44a9895226fa259c4b3137d16ce32d89b4866b0cd44dc451b830a1d920cbc1970a3516c640989b88b5f203c4dc4281830a0a022d6c81113710cde19b89b886730ce44dc45a982fa01f201ac177006905ae0c5816a8b43110c4de459b888e26f22ccc6571369164e32c89b48b1b194c4da458b832e268a174c2e9136d0b7e16f89b6833306644d34589928626fa2c3c947137d149e4a289be895712ac4df440f8332149a205c40b081e27222c2c9b50cfa244c32b455f8abe26d210dc245043614ae5b9811196d604445b4421b843614ac5968583840e2d1c597821909ca13bc10281ef0a4a07b456089df1585086e2958b41168a086a2c0cd5908a2356a2bfc2c3059205ba2bec86d14de21ca2bdcbeb0cfe2fb20e9c67703a5132615284c90adf19ec0ba45258a4a2b521b6c36d1c3d15a61b68e1c8a5714ac5af44ef89de2c02272c4e51621159e0fb8a0103f5155e61d86f11879154e6ac883d1ab5153e61d86f7187915363a485630ce9152e63c874d18ed15266248c3b142a30f22a3c0dd13e2036a237c46f136d0ace15989be8a8715543dc4381870226fa2a0c13f08b514fe1a4883d13710b9617289b68a7b05dc2a7453b8fc21f740b8422d9a0e0bec684419d8a6a14dc0d281b70a5a2e640dd819d165a084459a822d0a73067c5a4419d845a067c10e8b4d16c606745bd453789da2f0a29acbd5178914ce2768bc08a5b091c296852b0a5f2d8c0ff821d169d14b65bb852b16ba2d545ba8b6b13f22da2295c1ff1696086e596820783a22cc20ffc1d104222cda0e8c21b0a5614b410381ff0a4a0742296c4ef160514ae2728b128a4b2b4402c8ad2831f32140c78c868a4733040c68cc28a2b333c2398cd08a03363c44b8d8c898b37bc2298df086db0db470d84c51c31) (ReplayFast.packedGroup 6 0x2d540888264905720b453b882a84932cb4124490590ba33fa481c9b910fe10c22b2c7a30ac904de09b847091ff05e40bd82aa91fb26fc1d687c891f7220c6228c5891f321046da488390f6220a2e9c87b0ba523de43d826c91df21ec13348ed90f618aa475c87b037923a643d84ea88af1e8c22b446d858a11b420448e7937e1fac2c448e58276101c1ee48e3989215242ab86cc882b13440f94413882610540b946998d361a6246cc89511b123866838d09045a17f2237c6750ce6016423782de91b305c43d1887491ab16cc51e859291a71c7c39689ca919f19e433e82ae911f0a9c447859f05a9233635788ba918708a411189c89183341c23e8d0890f7319c1278c64843721ec10d88bf917a2f8210dc21b17f122f65f58bed141a2f62051c1f3014607d23cac3690f2922ee3a1863d0e1d1a964df82850d491af61d686bc86870d0c4df48b5905229c4415489d902a226e40b8849016d22663b5853b0a35225e4da86770bfe164a447c2a702ea1dfc419488d987608ec61e46238c52188c61d8c3d1866285461345258a4a21e2442c5250cd1220e128827090f7086c5fd48798ab219b2439c5591b75214e4298d5f1aed174e27786c503da1b1c2e9452384f21b142918cee90cf09e4675485d84f233a2429c3bb0e6918c66bd873a859b0b3442945658c621592375c39d0dd516be2d789b890b7180c2ed48559302161a1dbc3b70501214e239887f10e90eae6bc873a87530ea41d5816e86cb0e0c1b248518cca19a2014c0291369213e405880f13910d3e1a785531371212601d803d03ed21166b188418e6a35d41dd48238e561fb2410c81d0e1d00a651187ef0052121e243886e902f018c03981f6890f1e8c3d08486902b010c03581f68db319ec36c4487903a036e3a1863a805318bc0448889093e121c40b80db093e121c0448817102a04d4410881103ee00f4014482194461fbc2be40db910e204406d40298712225443f89b9050a00a40138102903b1ab43558170902f01ac0fb8810869f35641a78d5a902b127c24389b50fba18bc408481392d2162a408c48d0fd91afe6a886bf0e75203e68388071a11202e6848d0705ea26da403c2f9136d200e34784ee8fff18bc3fdc7430e2d1fb63898a650e211f9e3d184548fcb36c46da47e18dc2295436f47dd83e601840fc47db984e155c6178c4488c3089423047d987e602ac1fd47cd8cee182433947c9937e13840ee84ac8f8f1fa43f681708a9f30ec61e854f0e02272a205c10d021e102c1514549989615246138c2e897325f425c47c587121fac2be47c3849e0d023d9c0b9017605ba3d7cd671bb635e46e5873b0f5715646dc47a788ce0fea07ec0fb13e203f23cfc88910fe0ce23cec77513691e663a286da8f2b222443747758e861dd23c9c04f020511064dc887f08811e4609a81f28f1f169c196478d8f02146a3c5c2f713911e162d381028eeb1abc31d4773911221fc19a46998e861a623b2c1f3012a07da3b0c10d021e27221dcc9bf09820e5a1b9c9bf0ec20ee41b983b68ec326fc26385b50966077c1424373850a0dca3adc2a1136d092608882488d53131c19a45bb8b761aa2364c5bb0d911a262dd86888ccb0b3c33244ef8df20b3c27747598b7616f21ddc2cf0775180e363860284db1b1413647578d8e1b140f6818f19f909c636282708b8b1b1c0f685c518b509e636282788c7f1b1431f42318d8e08c210dc6c7043513ee36381ed09f513ae0f686c70d8a13ac691475583da1b1c2ec45c78d8e07b42e3475383da1b1c2e28c548ea31b1c0f684c484cb1b1c0f6826484931b1c0f6824883a31b1c0f681d089db1b1c0f684ed18611d3e0ce861c8d0b16ec342436d8b760db22fdc5bb0bf51cf62dd85c08cdb1be433646698df219a239dc2cf0a0114961678d7f0a491cd637c8daa8ab31be46d6446389c6118c1c2c38504b6141c20744cd936a13342ac867b0e6916be2d78a690b591ce605e81008e6f26d42d9873594a612f2399c9bf0d5e26042c447318b3e20b2300c13f0c0207ea379cdd30de63752397cdd31baa241448482ae8e5307b436382650af61132393c7a310fe21ba06fc0df13ca038a392ccfb19ba3392390c6f9059e36c46798ce719f6345c6948d3d1aa2359c6bc85011b5a36e4383871d9b6a36ac1dd8d751ac6353469c8d270e37344c38accdd0c351c1e2dd8dcd05061a0c2fd85c10dfb0d842fb86f5872a1bda0cec6c7178a1bd40ce46f9937a36941d38da68d8f2e2c09f8b8c8b7716ec4de46c58d8a1b1c4dc46f79c72087a37ac23104351a9e35389b88acb159434f46f3921a242c0ba46f19302263425946ef82ca056c41942e78fa20b9a375c2870dd30a7414046e78cee182433a46c38d861f022fec2f102e507364da86770bfa073451e85b28db319dc0ba46a99b9a1a0c35482839bb60dea0f7cc3b0df630f20e8c1d1033e07ba0f6c2830abe07b236bcce519f51b4e1fb8a1b07f50a3e4dc8779135a0a3a367c089046a159a366cc13183511766ac845d1ab51b2e37081430db51b266e1837b0cde372c6ed86a88d8f32841468ca2859f36041678d828d8b32843bc8ca28d8728f43df46c19aa2359a03fc07f0b511afe6b38d788d7b11942cd46bb94a212f235ac53f02e51aa634285c106c217dc2c8c52d072a18622a8cc1b185d14f62a8853c87b7))) (q (ReplayFast.packedGroup 6 0x26fc1cf84a8953b0c2c54e4aad817201fa481c90313712aae1c48a6c9553076c4f44aa78166226235ac6b51ab110966d88424954b062c2c04aa38e560d02514ca29137d28161fe8a0507f11ad66ad834f0d6913364da872b0c5e1332550c9bf0fd62a7e42a8a7d0e650ede1db816e953b02140f248819c1a220443984b90fca1c1a54dcd530cc621443378685142e136439e8a999bb6372c3d583ab152f25546b4484b94c220b2421c8431096272a46cc0b3015e02c446c4a958eda1e32549c42313552a4644a82d8951f036c4db4a8d88e6168203fc09300fd245e48b881294ff29fc4df48e3983630d4471499580e6018419b4711849e1ac43884961890605cc2308994884709243018be113aa30744b084230fb507364da862f03992a2e1b48a10951326fc261839b09552a1e31e83f08b5f04bc09985ae92e32d54088897093b7358c4ed4a19912a2862542c57b136927ee4df897d11cd27e65a08b55022227ea440cdc313f1204e440881292eb1ac43ff47db8492180c5f089d50baa25943ed8c130d9325d436485e592761792541c6b10c7522ee22b88ba9503156c39b4a7f89c20c0206dc0db0eeb26fc3ba44cf8276101c1ec448794660552236c44f0a06093426742ed925a0bb427340db81b6115c43f846d0fa621ba236c4870a1211b2243ca7f11fe1f8c43f848694ff130c06d887f07421f4c53f845710dd29fe35885090d5e12aa53dc16f14f327443d9808094e70b8c538c0a705bd29b63ad82de94a3169c5284a6b92f21962531c92111a51e2e4e886a48e8b1d1453144e7987630f42738997046e0bcc3c54a658fa6292a531c6ad0c7529863ad847e94bf274c38d89c1045a265c48549038fa6258c41c890294bb137c207c387081d296633d859894af26243984437854e10dc0ba4a55903a1e62529c29b02e50556230815502e521564df86af10a9085610a820f08b529463ad88b4837f06fc4e449c5908227146b144b9937e1f5c25c45438f46150a527c9c91186090c0fb4a4d813e07c2525c8950af92916229859a948705ec5164a41847a08e40b94a3f9bc61cf251dc6dd14ca1b7a44ec08901c91c66358871882ab022444e4147828e055436e4a3983be07842bf4a37849e1cac06e432f865e28d619084aa946708945154a2d82f205ba515c13b08b528a62c38a7f0a4d289662288ee9447205c0b94a219682242250ecd150c9d286e4708189118128662d2882e8d9f2384367884e899f133c0cb4a1793e2087a50acd630c61284605e83648b6f219c67f41e583ca16da09bc1370db9268e66e89a310a5283651784aa9417259c2ea4a099a2a27b2159c2ab0565281e2638a03811e07da500ccdd13f927fe39289d28fb7304c60d85dd0fb527f62f784d389a633cc30d49fb982625b64ba890b127625b2496cc3b187a139c49649f990e6372c1bd88ed9bb61a0c37e48998f42030444c452391da148a475c8eb0a4527de476863e93eb23ac31f49f192ba182a327c9450c9d27be4a28d3e93db251469e421b8436254a477cc5f11dd251e5fb8946934b26944da46bd8d7a26f2236c46d13791f161c187c493d71aac45286130d39168e3b087388ac31ab42d1874306b114f62b0853c93d3020c2db47998b4a1e624efc4c30955269e6b38d451aa10206049808092db25b447b499d934e374a4c2c985133925ee62285e492ab35146a646c992f6220a1d4c4c3075212aa1eac9650bb903b607683d489a7344c4aa44258f561b22211c55718890f8e6e98dd507c6109421184d293bb21cc6e549db9b9618c43d547db8fb627661158c4493af317447744139ba6104c6ea49d597ea251a4e9cd1112a927460ef81e102dd269e4d38dd4939f259460e49cd92ca178a2b4c56912b1271e6738cfa938b35344e1cd1112aa34e24e0cd0705e2342238dc71b12a91f6e60e8c270fb624de61789369377353442249ab98b2220a4d4c965183a30ba040c0810b511bf639e86fc92df25bc47b49a7884610940b949a58cee17fc2cc459d8b3a0b524d1c99f0d19268666e894087b71a9c52183da832f0dac0cb499f8c36263a1eac0c3054e16741ea499d8e960662264c6af0ffd074e0e981750ac6132221bc77f086d1cc641d873093370a9c2c784708e3733cc6738cfb0e35265e61d8925187926560a5816a8bef184c20c4049806e012226cc5f712b112de4df84b709b216d243ac89510e9174e4948b2d122a174a2ddc92b0b751c1e49587068e4324ac49487209323245459687288d9324ac364498f92521a2a4c5c915165a21ec3ab497b965a171648a85c48c9f24a4327497992520ef24bacb2d12e7245427d4971965a1d524b7cb2d0b8f24542e3496d965a1d4e48a87528ea32cb448a875092d72cb41324967965a07424b2c9150899258648a8b2d09d91d3e48a874e833b24540ce895f981e30924aec92b06c12566495839492ab24a46934953922a30324a3c915181525164948d288093012401a4941922a24a459688e999e623a237ec92b0bf61bf249dc22b184d24de623892f9826178a496c237139117962f28882882b04d420a49038eee240a495ce21131a388a494cd1d0fde347a493cc350a91249611f891b847605ca48acc010d62300a260c9bf0982243e18284aa877326fc2848305077123e66b188f8921b1eac6e5490b8bd623da484cb2d120f) (q (ReplayFast.packedGroup 6 0x8c457689cf16de2c4c49389d7119a33cc2db819d0c46148c5968c27139a383c6a289610f8a227431e800d001e00cc015803103aa23344db802f002205dc45d89b50742119452284c30fa61d0c43f8ab3070612ec539875b15120b9c0c582a301be0d4c2d786f10d622bdc3c2c7850d950b9e15389b50ab60b9c3dd4a898e861c4c4108a8308822a240488353146d25866b789608bc3354432e8d6710a20eac2f04a2998262dba4b0ccf31bc633746728b8719f62bfc54a8b30913b0754466837d87420df23e2c63d104626d2391c9b50af631445e2869913f107564da89bf03aa1322388c9b51232225c36c8a8102e907560ea84258d5e26fa0eacaa1005600c412789b50e561c8c0bd863d0b72075c6288bc504622bb45898c1311c6275c3a78c1b0af62f645a08add16de2cb44fc8ce716522e1c6d887c5136e33cc0ea8cfb011e13445988a3719ba0da46b787111a620c9c1958d590cba214467983991a8a35446b383ab084a22064208d631a9a34ec4cf8b89027629341ec4711936a1cac4db81d5006200ac0478a3706d235bc127872302f618f42dc81d70d26042c4ce8cdd0f8a31446098bc504622bb460d857b17b22d0456e8b6f1626238c4eb89f919ce2ca46798cfb166236c43a78b2d170e38340bb8d391aa6198c4288d451102383423585611bc61c4435a87209103378c54d47c598a226d43918c1302f62f141188aed183615ec5ec872b16822b745b7863d0b7227e438d44259bc622020ebc109113907565ca817b137e18f4018802f006600440bb8b91084a0e642cd844b0f8a26fc2dc89b907321f7c5148a7315b2042c084810d054604ec267828f08d60a4c2b081d712c226d433f81d4884b2e4462889b50e46304c0bd8bc504622bb460d857b17b21cac5a08add16de18f42dc89f919ce33cc67d8b1311c6275c594871b166234bc69c8d530e9e2cb45c389b91b622e4c7068d450aa635346b38d630c62378c2124b9198a226d43918c1302f62f141188aed183615ec5ec872b16822b745b7863d0b7227e46738cf319f62c4c47189d716521c6c5988d2f1a72354c3a78b2d170e26e46d88b93172a3834018802f006610b421c8de3173638344dc8d2f1b622e4c5c889bf13721f7c51485b9173f29cc56c8b9d854623925cdcdc306f619bc6a286fd13b7154c6a68ddb1ace276a5c8cd2f13720d6c5c84b95936e11925c9cce719e61c6c67d8d391662354c33188850aa6359a5c8cd451ade154c3904ad987961e3c08146a9811e1aa2388c4d1011e2b6409d82250e212c065808b8f9826238a590cce516412d6602c8b58839b26d439181cc971b19dc4da4b8b99ce17ba517c3f5145e0fe2526c0a114992e2647089b6970f2dcc5974b8584922e0e5768bc6970315ec50589cc953717bc4fe8b331a722a6a575cbd915d52a6e6e18a9a96ff2a144e64b7d9ace35445bacb3316e733cc67d47498db219d20e9c7490c5e074a43ac88710e91c4638881f096e31ac43a6870e849309244ea8947117a2b725b7c3d5163b23ec58e8b3984562ce25b6cbc512cd2d9e5e28ae896b711945024b5980ae19aa5abc3ef05bd2d3e4eb88ec897726dc2bf84bb02dd2d1e56e89cc96871a844114b39984e273259bc6af0e1d259e4b389d5128e22f45054aeb96062f844a38aed178e282a3a7c74f15d52cce68b89ec9663345c4f74b2f9a2e193a596c86715c12ca64338d00964721745704b2190ba340258fcc4711dd2c7662389aa8ea31d4460f4b1b8ea230820cec7510339086e10d8c1e9627086c6104b11843606724c8c9910bb92ba64c885e290b7264460e42498492216a301c2490c05259e4b3885a8d932ba44df446b88d626fa211c4230d912b9657289be959f093c5674ac181622b02587c4af137d2c2e41b877b08512c263e38a4a95d7188c57588ea9607259c3014b01984e155c56a4aff9b62197442886bf0849235646a89b495f707745194af98142116a1cfc39f137d2bde2d2889510511fd63fa89be94ff26fc261839b03ba29fa579c4c7095e1e72578c08f0ec90e7e1d6839e91db2b8466e885c8bc31eac47645df8bbe17843354aef8e5626d2576cbd90af62b6a575c8e313ad2ba63e987ef1372131c257c4af14620c02552caa50d69210e4218d5895cb130c571c39b0b692b863238cf319fd2b7e3078a5495bb09242ea4adb97c2275256cc4d11465161609f858495ab30cc624459d854e16740ba4acd959a26d2569c9bd058a10ca55cc20f140d0e7e4df84e1073d0ace15989be94ef05c43f38ab890e32224437c87114ee21ba421c8431ab528a626a84c314512b3e391808f0829070e0e189c8959b15742c64acb81de03ac0838989086d103626187908817102c20684110ec1117e5208acb148208cc22f4acb88be08d40b948ed9b9623b2410c743104104c637181310db52b1609f8350958302bc3f386348ac7158c33d82a4957f26f42bf83f0957b077422d4a918b4a26245484abb8b02061c35a4ab98f8e2612235c2d313f5117e22f846b13912836284869f858a2aca31ac6350d3d16be4df8a0d095d10d63a18434887726e421885af08752ace1828a8a9563096402b81b2932326444da49df93be26fa557c13902661b723a8c21b04622f12211c75108452a4e3a88a92952b297c4db43a9875226fa4c2c8a3152912a64918984873f) (ReplayFast.packedGroup 6 0x1e7419743a98f3a0ea225bc79d096d0ee63ce83b891fb1e7447e43438f3a0d0a352c79d0d490dce3ce837287031e741c04bd78f3a12b2577c79d0b690ade3ce82b693bf277c4df4341966e2bac5a08b5515de0d025eacd450aa626ea511c765144529464db838305be294408146a98d520ce23d3c73d029228743d34aa9861e2aa25e6c6af0e1f1d0c3874acd936a1cac56649a1933e2eac4d04bbf8dae2aba56ec67b0cee223a3c9c10b0f250df64ee868106f9298e4dc8d2f0aa62b720e9ca6303a51aa605686a8955f304c5574b8d8a9a28245d5897a95bf030456f4aaf9386233458842dd93120b7452a4739854a2e3209bcaaf0fa6167c09b44598ad22be2213c98d13022b9209ec13d084d0bbe2d3859f08b21ce2176c2ed05de139a5d1c96717b215ec5df4af998262a1451249ff98262c0c10d8aeb11c62f644da8bc50af6282c4c5455793fe26442ab8c13043528fe66e8ba2943b027c57c437d943a28fc5db837c93bf0e844ef4bcb974a0dea5e4c9c717812f0e67985ba838722140e14bc199ba134a5c8c725172117ee36083ab121a2e9426c8a170bf62e0633788510e4a2e12234c50508d22972544cbd91511070e3378a1503852d6e3ac868986f62ed20e1c90d03850df6344837d142d2c4666e8ba68da71b4c5ad8a538296294a544c9b5178a2e02076c7d301d91176697854d0dae34bc4dc86c115122c4422e46bb936a156c33d86bb14b12efe5058b1c94b329644da4bbd937a119455f4a598ab629625ddc13507b121d659b8aeb168221d45aa49a995d62f644da8bc50af6282c4d448cd975623325dcc9c31756242a5dbcdd706f52ed66a68a93075614944228ad913ba070a5d9ca8516392ec64868ba4833b1d440ce4baf963606725d6cb6d16352c762b48b1c9757009443889969753224c2544ba797161d620e1cba50bf6070a5d1cb8b0eb235325c2cd451745262e2b48a2492db20745c24423884625b4673898a947f377451f45fb9bb617ea5d2cddb147d28766db8dc68d0b378c34246899bc61a22330ca1d0cc12e8e5978660974325e43304b9b943a19625c8cb2f0cb1134e2698b3096af134c69d41b18e9a06c45ab499b933626e25c2cb8502e11d063a089ca970b183c20c4b43804a2d0a376c59f0dda1f825bfc95515252d0e4388a41109d1d163a28b4292d7304c5e28249183625ac5becc1316de2a121b6c9bf1b6226f46f1850906da2dd66b788f896af016433a47998d6207743cc43ed87da2d5a5a3ca090bc20094438899711f52ce65ec8b469337266c0ba4a25944a2ce458f4b47936a2f142bd8b46904718bc4114aa39b6e2a8a59bc6031709216e5aa811110b52c4e5e2824895231fa454841bf8d6a07140df4add8d1a2b721b6cdb106d91cf634c89b486db2a54141873d09b20db450b41c389b2285a0dfc1c3030e06fa588cd4d019a270a1b6c36d15ff2a6c1bd4af79b6a2a520dfcd591ab61ad41a68345037d2b766b1885295b321cc3384aa390e6373254dc7ab0ce12a563d58dcc9527354c6b446619aa21982544cd511ad127fe588862693232c44311419d833a188a342ce0f0d0917ee70785fa89b3383c26c478b8f1626fa354c6a913711b263f586c890b72644124885a92c325e432e48cd96fe242a012c02500462e22066c0c3019a2302083c0ef020e2302438c01b003a2e223acc4d31a710ace4df83ad0a120aca390cd3114111c1e4e98b308b7716dc2f0454d99ca15320e1cd591ab62a941a68345038515a64e783d48a9b2ca45ba44c199ca0eac5948b7c86fb15a46f1875885cf19ec2a641d5936a18f40ea8031005605dc3a18b370e86023c54187ed10420ee451b87a110e107566a289b502f62f141188aed0c7a2f644b084c105ce36c458986fd033a188c62889d70a4607540bb89b91a5e1f4c2a98cf311da25e432c85b70bc235446b388850b7636c44dc85531a8a34bc62889b502f62f141188aed16261bf44eb8bd9033a188c291863d03aa23b44bc865919e6258426085b70bc235446b38885119a383c1be85091ade29946f1872110461c8a2ddcc270e86208c30a8989166e378c70789ff0a1216ec5488a548b77378c5a089b50d32304c4db8db10af631445e28b550e46044438d8d391a9a358c31887ab0e0e36d4429868d134207bc4468a1b0b7527fe2a98d451ade2994391872086fb07541be49a38986121a4b0cadd14162d045518b548b771c6c69c8cf31bc636c46a68d630c621eac2dd889d934636d237ec8e30d32304a2f0c725166513062bd89cf0bc10b9e0ea83a1136a00c401588cd05ce26e437e850909821f161b4808f146e25d237ecd6f1bc60b9c6988c51178a08c44da817b15da2c4c2bd8bd90f8a2d0456e89cf124e275c0ce86230a4617845968979119a383c6e189b719e616dc6a2837b1b621bf46838d09045a1f4466e8aa519ca196467d88511666227237ec37b1b6228246a8866310a219bc37e88bb9bb6372c3d583ab152e27fc69c489d8cde35443d786fc8bc315ec628869914510b9e5e28231136a05ec5768b130af62f643e28b4115ba273c493819d0c4631444eb8523119a383c1bd8dc303aa36c417385091ade378c5328b550e4604445498b2d19ce2ca45c38ce719e61c6c67d8d451662154c2f042e78aa631445e2817b17b21f145a08add136a227434c8c130af6)))) (q (q (ReplayFast.packedGroup 6 0x154c6a2874301da21fc4da89a90362062c0f781cd0c121f343738677054623ec67988ed182611bc02c85bb14d62a243ad810314a21b0448585a702da2c443658147105a35346ea88351072070c6d884570e261ddc0e941b1936e11941d682c50a1226d45228bc5056e0ea41c180bd10fe309c5aa8b030aae31441668bd9175a2bac58089d70a461f4c6e18a87070234bc2a98d4501da0f6c6098a8917462cb453583730846265c4858bc30d82118c07689b7058a0adc23283a9017a0e0c28487d3059a2f641c08b5502222bac43f83ad150e26d452283db18a22f146098ba306e6108c4cb88c1077235146e18413004204240d884cd16820df20d8c7770d561ab423283ad058a1424522887f0fa62a1c15381750862258c4b4846d0d561ab41c180bd0362056c3bd845c836320b42d386d505de040c46781b088db2c2c377845c8827142407689b7058a0b345ec82b7070211941d48b5515d621fc1d68a870fa626d452283db18a22f146098ba306e6154c6978d45175a2c044eb8c271606155c2918b2d14d62a244cb890b17861b044608dc31a5e154c6a28cdd174e33cc6a6899f142a298c29289dd08262faa231cdb106f628fc0e1445d82e215543db4423830e013c3c982a702ea169c0b08aab10590dce2a98d2f1a8a31445d68b0113ae309c58185570a462cb45358bc5141626d42bd87d30e86062441d859f0e6220bc425875b155633cc01c8cdd06e611740b98d4d142a14942038bb1145e185c5ed43b9936e11941d682c50a122a1c387437d8aa634bc6288bc5136a2e8c5ec8bad15d62c044eb8c271512242c5e186c11606155c2918b2d14d615ec21189c31a9a28542928cdd077233cc53185d306f90f6e34d86bb0dda0f6a1dcccdd19e6267a1d4c9b7077214241d484630d5a0b341888adf0b4a0b1423283ad150e0adc3a18a19112a20ec41b88b50eb626d436c835710fe0ba423786090fce11f4265446388ca0eb4162850914890ee61d485090d62277a1d4c9b7058a142423283ad150e16e21c0ca0d136d0ade4db82b6859b26dc15b89b701b626d215bca0d13710ace3a18a8284171fd44da42018ac61672076c9b50d522a3c1c0889501da0eb45ca86a90fa6142410081dd122e0acc55482b7059a0d5c105438181da0eb45ca820103ba118c1594201972a080402c89b7058a0e0c5394201875a2e543548509040203b41d68b95131a1f64284838106ba0d5c1d483ad00f20fc21d4c2ab04170fc40178a7284031d0c4da862f031a0804355860f02621d22100c9b50c5e0804057c0af016a2082100c9b5158205c44db82c505360e0c174887f148a1f9c3b582f10f81074e0b486c281db26d43178b950d521f4c0c680ed0ac2262430a8743136e0b141c18a7300b20a9436c8add0e6204c443187810d561a8c32287ec81db03b416289b681db1cf40ee8b950d520634284846d07420ee4261840913be12dc1a1859b061e0d5c22583a909be1cf42618ba9136a18bc48183d1157a0804461820b0322168c07681d30e210ea60ea83a9026a0852231c4e1075a23f425f89b70046007c23180bd0706014c369840b079510ce6d88af715fe2f2c26c42dd9b6235bc66e8c510af626f406d8bd904622b6c58d86fd13ae2ebc4fa8b230aa633cc4828c13184e15445a3896110a21f4c43f8d450d820eac5d88a9b0ac213645d28af717aa0dcc5058b5511b22a4416e437398262c745df432f8d32304c2bd8c27139a35146d88d6f0aa62f141188adb163a2e44428877514ca2d54176ccdd0dae1d0c6a28699182615ec6138d6f0aa617ec532811105da208c5a089f917921b041d5836d0fb63532176c11119ba1b5c04784d10c5e26f4232839906f635146d88c130af635bc17684d1073228e416182c915de0cbc3c583e717750bb621986bd148a0754227837309ae13741f7847f05da242c5e486c107562a6c26c8ba515ee2f545ab899f1282213c5a0855d0e561c6456280a28bf726f434c837b1b8615ec6138d6f0aa626dc67980db1a8a2f6453285fb12df208c5a045fb98261d4466e8b1311c625c45ee8c13033a33743a88b1311c627dc3268db10bf62f123edc9a116ad17ee6098cdd16aa1f6c08886d70bf61c1c5e48bab12dd2fde43f8777123227ac2a18a7695e3131c5784bf385aa2aac415460181d626d452c8711049e18025f8c553134d2fbe2a689608cc335143304bed933e2d5c5ea46cf9016203c3678bd793ca293a572c4d517ad0ea615583a887db0fb45724b9b97b21c8a55cc1dd0fa61b2455c89b88e431a244e1802510e21d02330cb9b0cc2154c3904bb19b62370c1bd8bb097d719bc3424bdf9a6235145d04bdd88b224124e2ca1b15762712354c9b9011e131c18283690d51268e62888fa933713344cd42b38566245e27081510fb11d060ee89a28e27234c48b87410e251f6e5aa81110fb52ec63378bb109b11a165d284d989b21a125edc137137125b6317896c95bf02c456f45f7914a17da234c25b08d1116660984588e9f238c3a78b4e8feb2f145d144d989b2285a3cec1df05550c4618887f489b31e7426c49df8f3a277a5e6cbcd137d1a263ce868896b71e745ad41c38f3a070a2fdc79d0bf52ed63ce8bb48d0b1e74342436d8f3a0db2159c79d05651e2e3ce878a873f1e741cf4a7f8f3a29fa587c79d161d2b963ce8ae4865f) (q (ReplayFast.packedGroup 6 0xa448c862f0af635bc3e3896d103a17e430789eb027a2b3452c81311b8620645a08a210de631440ce8d451ab611642a68b2317be2ed467981b084171d0c07689bd149615945848a830d92263456f40db81da1cf44da862f137a036c52587c31571036e0ce8cf301b506766288bc516aa259c4da857b0e7a304c58e88231441036e66e86d704161cf44de80db033a34c44da8823098e07745cd82cd138600944388461136e281c23482b6859b0964076873d18262f14118821b132233745aa896711c627dc4de80db153a31444eb8b23033a34c42a68bdf1a8a131c0ee80af136a18bc6b784e1075a2bcc1cf846702a61b24184850509fe290c4db805715620b74076873d03ba00a44f587e710da20441c482cd140d0b766e187a7037e1a22105c9b701da26f439e80db19ba067469881dd09c22bcc18486c90dae304c5e28231043626445aa896711c627dc54e8c5113ae2c8c2a68bdf136a18bc2be88110712082c503804f04060b3610680fc8417351404781dd015e00a44da89190c5e082c6ac8d5b0d6a2a9442682250c01082e0768d6f19ba00a45ad8dc313d629dc0bb87ed159e05ba0cec9b50c5e06743d08029123221fc3bb854310410676076887f10dd036e5aa822b137206744da857b178a259c39e8c13137a26dc06d8bd9141608062b489a2833b1cf46098bc50462086c4c88cdd16aa259c47189f7136a26e44de89b701b627fc5918cf30052154c69780af0dae2f0c5f78d45033a070e5fb8dc2833b26d44dc80ed137a26dc06d887f0fa6154c6978029123218bc66e873d1ade2d6c34487211386093c083889713362e6a057c9b50c5e02ba0a3c727104100a64da81471682180c076873d1826086c4c889bd038633740148d2f137208046d88d6f0aa626dc67980db0dae2f6459b857b11c627dc0ce8569144a2c8c2a68bef17e221441d5843317aa270c43880250e8207566138c51155d06760ea8970828f03b44de8029137226dc06d873d1826067439581c319ba33cc36b87d30aa6351469782011b6235bc62889f5028e03b439e8c130ea2238c43a84570869051e4eb8b230a9a2fbc5f88851028e0eac2198bd51386009443880cd0e820f8c16e8bc48387070c0eac0ed005229944dc41c396aa044439e8c5112d625ba014c08f038600a44db41c384021cf40ef840c805300a44de81c303aa00341664029805203b44de80db17b2299410588230e45082e6d880ed1ade35140148cf318a226f406d873d182629945aa820b17b21d4431783410e9e154c66e89ff120a2e444288bc514161b5c27f850501da35bc0148cdd09a62fc41d58cf3137a036c5ec8c510e7a023c10084c3065e10cc0ee8afb09160ace3678bec838700a40e18285137a09246288cdd01da1cf46098029137a036c5ec819d13ea1d445aa8b6d11c6275c591808f0402130c6d88d6f03c22ab405c84850eca2f141058b89184e2c843308a8910a233cc176424982de15fc37541c381da2992014c2b301da1cf426189bd00520bbc3958b4114b608040478567161e0b9c20a81c3002a0044143877310de11cc1db89b70539070e076873d098626f40148c5105de1cac5a086031826086c4c88cdd13ea2f1412488e313ae2c8c587898d13be080404787650ace34c46d88d6f0a9a2f7c42881c316fe0eac5d88d451a9a0db46ad8abb0df629fc3068a3b1032207c2be42e7978a09244c68c5101da1cf4609820f184e154447d8bb3187a24242dc86d1149615943f48a54838726f439e80290402023c2618765082a3374177872b168234c45d382e7062234c466e887103850c460b9831103aa29ea188c9bd01da1cf44ef84ff0402023c261876503e6159c1d08c51182611840b98a23132e309c4ca833b0f3e242c1e6836f10de2ce422f8a8c85cf00940e1c9c3009333cc36b402981da1cf460982ef0e562d04301821b137a34c40478201098636c46b787ef06120c2c6a282e7093e00a462884150eca2e245e2828519ba09240e18a4b03aa275c4db8cf30e9e2d5442d857f120a04443d9896b00922d1c33086d70d6a1b0442889c3075635341b642e785ce26dc0ef830b137a0e8418489d103aa2ef2173c30b137a0e8439e808f0402105435281d5136e0b9a177c62f0fd90b9e4de82cd87422ef215bc9b50c5e090c126824f1686116c2a0813b11aa19dc50d42019022074e31789b4839b304c5d98bbe838703b439e8c130462086c471896704922d545a08a4b0fd21d12076c0ed137906c66098b6712d605b636b8bb9162103b607684e10a120d0a076c0ed077214243588426828f36c44288cdd09822ec2076c509136a05b428483ad136e0b1423289b5028e185454382b7059a1d0c18880ed15961e64173838303621ce402c83ec8363080421b85df11be295a076c0bd0a120eb44db82c508ca051c54382cd0e8603b41c181b103161ce4151805901fe2dc41f641b1856e14244db82c5070626d40a385610c2a11941d68a8707021d0c0d88781154e235c5ac82b307d906c628482c510fe0c4423283ad150e06c416284650a120eb4543817702e220742fb81d515a506c6155879d03061f9c0b886350a7a016415382df17e610ec1f78ae482db0acc4ef4147984e0ea45aa8b030aae31441668bad15d62c044eb8523136e0b1428482b7017a0e0c3e98dc308ca0eb454383811a5e) (ReplayFast.packedGroup 6 0x46408e81728a6b09140b8433b86e60cec33a429f853e0a02022c045007d0d062c683410b2514ce6dc8dcb1bb514c627285c106c20f6c2c8452f88022722295c7bb14d21ef2294c55502e1148604981028a3f1ddc1a1c7b906861f02090c9890db5047e090811f139114760a783ec8a33228c45281708a2f1db428d451582de076c09543b3876a0ecc0b744fd82f600d227cc8a7115205c2144c287051213de4dc887f098d13a611f81f088eb022c07043eb9b6637221c5cd351a9d063e0c78cf68497092c28a422f845e2f8a0cdc17d00260a140cd42178b4e1d3410b42ff9332165a023c38b008d011623a8044852b13a414a401980320bfa130c01904c10dde28883768523144414841b987d606e227ac5f503710f8e1f583e289cb17d41f144bf9a5a350a135cd2d1a81094e6818d188433086467740c981922ffa0d2c1a517cd091e0d28be4819306940648be8840b08145e741a5897e14cc1358253034a091c5cb44bf840a2f4a237c20517a106e670b81b887c738540dc41b79c2606da1edce11036d09a66f485c2843332c42724205840a09a40d28218829b20e441a84bf054d04ae0c18179029a04aa03ec17d010601f212fc74d04bd072e0c181ca83d3060c0f441ff87b60f8c0ff846e886f064c49841918322227a1f6c18302550cce19989b8867b0cf44dc4071830e01c2170c445137909160c185f0843b0b844db42118ca226d2103c94b137d07fe53787bc834b091429581ff034a073c2c141ff834a2d045a28207039f2cac05f41c998ce123463241bb937e25fc35784d880df01bc01c84368373386470f41b79c3238720d2c1ff16bd067e09d80a103f1049e0a983fa81eb20e441a89ca81d3185433540c98a6a14dc0d281b7048e2e640dd819f039203d409381b9039e2de45bd83ed01d22cac5b480c915f903a65828b1904222cac5b480e9161908465938b15164a2cec5a68b5516c107261088b35039214e20cfc1c9033e08745a68b6301ea2dea123c24709ea07fc29744f596ee07fc5ae8b5483ff07fc5a58b4907da081a278c6150e861b8a20dcdd30836375226fc37302e913664df894314ea252201dc03b007a07d2031c07300c607d20edc1d903b605ba1cec39d099b0f6424144cb93721ddc43f87df12b6131e40689b8897f1a1c4e542cb8596110a25bc6970d2a272a21ac7f9086912c623281710c661c5a245c9bd075a0fc2240c9b50cee18b42f98656887b26f421e447b84b2041221fc43f137911e647a88f3139511de1cd843a88df0f6c1f187b688db055c0ad87b6887b0e6421e4391936a19541c8865288d317fc0ba443b937e138421d44678326112c200848088cb1ae435b817088c70b4c4a1445d8fe611720a1c7eb082626040b086e1028605d222fc13902e9085e30b8217084d027600c809c88bb1fc40b8443f923e0e8421f443b937e0774258443782a606ca21ac7f702e110ce0ca84fc884f1abc209409b8b4e026a211c3d707be027c2028172882b26d42ad867b0cb5104e4c086da881b054c1f9431192fa1f5c41441e98c5a072e30888ad0be1072607a8b78836b26cc3c341a3935e165204dc9b1013500fe4d6803e8337021403e40f581ea2d945aa40f583d2066c0e781b9024e07240e58b3d167e2cac5938b1716322c345838af515ce03d40da81a3158e2b245618ab706222ad207acad701ea2b420f4c1cf0372049c5a88b53168207a41f6cb41165627ca005c99300150f8e3cd800687b71e5c00340038ec6000a1dcc75f00050ea63ae8002873f189400343938c42001a1c8c61f000d0e3e2f68002871b17a400143818bce000a1bec5ab000d0dce2bc800686db15dc00343438aea001a1a0c573000d0cee2b88006865f15b400343118a8a000a000c0030a620002177c0090a52002a176c52100110b9e28f800885bb147400442cd8a32002215fc51700110af627c8008857713dc00442b989ea002215ac4f100110ac623d8008855b11e4004427f88ee002213ec393001109ee1c8800884ef0e3c0044275871a0022002c2bf000909ce15e800484630aec002421b85720012105c2b5000906c61588004833b0ab4002416784fe00020afc27d0001057613d800082b309dc000414784ea000209ec273000104c60b380048253057c002412582ba0012091c159000903b6094800081b7049400040af82460002054c0a900090296052800480f701ec000407780ee000203ac075000101be037800480db01b4002406980d20012033c06700090196032800480bf017c002402d805a000200bc001002e000a009c0010026000a014c9b50c5e2f3407689b50c5e02bc014887f10de1e840a3402981da1cf46098bc50462086c4c88cdd136a036c1058b5512ce238c4fb857b0c5e00a448c88111372131c3a18a83011e07cc09f8acd144211645918c2702222d045748d310aa202bc2be8cf3120a2e345ef8af1136e22444498d6f1a8a31440ce863b0fda073436b84570e3e1cb45bf87950e5e0eac29285470abe16144d288430a9e286c4e2890b15b2267c346880315461a12057c9b50e8626f405786c9150502be076873d0fa626e404784c70fde26d43a180290c5e02bc3d18811150621bc0f983d30ee502be4c680ed0fa634c43f4873d18262f14118821b132233744da80db04162d544b388e313ee04443a18c27015e))) (q (q (ReplayFast.packedGroup 6 0x33cc6f1818e81d31b9c3f7817506f6177c6e180e911ae160a2efc48f1ade127c60084a11c1e378c343456f936a1fbc31786e7091e126c4e486850bbe15bc33f89b50cf61a2a33fc1750ed2146c345867f08ce22c440387c08d1719d430b852f07f50ef624f85cf00c207cc246865b0b7e2d041de468797b215ec34346899b621a240ba877b1b621da428d88b3116222e42c6855f01c60dbc08e4689936a19ec540468783a216446068c1f1866081411785711816306c2a48c5d04ce09e46178c4518b209441388ceb0e52178c2f5826d19ce34043ab8d170bce189c0de82190c8e1fbc68f8d29097e35647108cf3031d15be152856f0a321da428d46858eb61e041f98825104e185c36e466b8c2e1a72173c2ed05ce04021dec7ef1a3e07246288227184e304c24f8c0116562d540e88591181a307c6198bc5136a01ac5b48205045e15c46058c1b0a92317413382790b7230bc6228c5904a209c467587290bc617ac1368ce71a02018c030887719ba17bc68b8d290bce189c0de82190c8e07cc1668235047a35642478e211ade128470789bd1bc614146a283bd10fe34c21dec3bd0cb234f43328d511ace35e439d85590cda0be2137cbc5136a2f642bd826e85f326dc679861b1a26349c69c8d4d1ac635d41dd87351b76195c277868f0d1a1a2c6838d0905ea0be44e4465b936a1ffc35584548caf36dc2ce46538f523422328c06b03e90e5652487168297167c37f87e08237101c0a583fa822f14bc08b811b09050d8631f8c5d04a6099c1de82790cb233a43328cff0cd234543378d2909ca34f41b08d510dee359c1ca86459af20f6c39d86038b8214ce2ac85328aeb372c2ba45ff8546153a2bbc44f0aed17d60f7855702e9117e36586e108be20b22f8c2d30be9026e41e843280f301e409a809a8a3b173427bc5cb02e1026e49f893d126a026c25184a10c8a127404ec74301391276047809109ed0ea62d38828828b05e428e407987521284249809b030617c42e685cb02e2127432284a30bfe18843c0877b0f06185c0578079028a26042e987430c06109c357821b0b3e1b8c0b9818702ea1bec22d43a98942124c04d81830be217342e58171093a1914251833d0ca2194c1d486210c2e01e42e98743084e209c32ac87f10ed194e250809b030617c42e685cb02e219142ff4651830605c405786210bfd19162e681830b9605c4146876b067b26e419e89e7066d0bce10582f302e5110602b82e287ef013c1e54275809e05ca0a8c6af12fe253204dc645013617342e582d3030605c44dc87df0f020fda04dc64509fe141424e84930946026c21686510b9a060c2e581710c2e02bc3a1815108b61abc04e809113721f7c22987a110fe1dac22084f710ae059449982748ca30fec1e083ec813717342e589b90fbe026c27c855592b61abc13dc9811299026e2df85cf04f6024404d427b8b9a060c2e5817113721f7c41e844084eb1bec371409d8c3a1c5c0e9409b802e004c09a83dd07ae07cc00282bb0906101c20082430546272413a827b01be017c147810307960a4c04e809a87ef1e842aa4145828a0fb404f83f68c8b023c25189b5026a07cc24684c88c77229c28b46218f02188231ac7430d5e1c5a312c13507ad145e3d085168c431e0c1f9461f8c6e168230ec24f03e518363b282a286a3157c1a846038f021e0c1fe44558b9a172c22a460182e20b4c3c085ff8f42146a2fdc5bf0b9e042c07245f7914217d64be894c814b03fc05280fa8be3173421a41658f820d0c0b281748bdb25fc2c4459188de06945fd8bf90b22176a2f4c6170c2a0fda231c9bf12fe118a2ecc88904970e2443b418f840a2f845fa8c0b183630bc6228c5904a209c4125818f19ce1a2c67d8d111a4e34fc69d865d1aa619946b386691af219bc39d84e50ab20d846dc86f71b960e542bacddb0b820f6a262cdf90ae911363638bd903da2d042ec844d0b2213122a2cdf90a8914c66fc853089eb37e427a45bd9bf216f2237c6c708dd091e3638246840b1b1c102422f83da1b1c11741a58d8e06922a5c1ed0d8a1b1c2a58d4884df1b1c36281ed04dd092e0f686c50d8e092a0c7c1ed0d8e1b140c745e781921872272cdf909c906e66fc81b887c737e41f142699bf209a22e0cdf90b810a363bc828d1371177e4e4852f08960f722e9c15107d9170e4de817b07e116e661d823f18790a8615088328b5726e404783328b4b25fc30a86e283f704fc0fd437d90760df441745a3811e0244263450199e6345c39242cf8df20b3c6d88cf319ce33ec68b8d291a7a35446b38d790a0236b46dc871d0b3b37e46e682830d060f8c2e0859786c20f6c37a40c98d8e2f1406482050349165623e82e28b2315ec5e3404b809600dc01a458586de0dc44e445838ece1df428d457d880e101424182a3006e1a4a08ec11d1371055e0b18157106515e60b2815b105915de22589c88aeb37343418531050515ce6e38dd68ae315ec5fa456d8abe157406e406581c2019406e414d829a06444e5439f873e164a2b3cdb51b8d15962d3807c8ac7022411a81f68aaf30ec37f8c3c8aab1dac28d454f812e02da2a3c9b50a57156c48f852a8a8b370c1bd866f1b96376c298453d8b3e20bc09c86e08a5f100c2974539906604cc41445378eee232a218c5f3048904763b887c102ca10c208ccb6b16d2) (ReplayFast.packedGroup 6 0xc2426589b910fe26f424b84a709421fbc0ae815f02ce0614317849b0396061428e816702b20c240c2815f02ba1fbc25381ab136a18bc4dc887f137a17cc1c080ef071205344dc86790cf619f423682a8829b1d0c24640ef899604fc4da8541137221fc2f980ef070200040588877053219e433d867d0c821b6415482a7126625444ab85b106fa1e940a6874b09610a661ec82bd014203bc1eb844b089e114c4da862f136e26e41d782a9054e05d449985b102961eb411184bd0e0619d402c82df06fe10520e5c51d05ce072c49a84c70b5a0a64137883b0db20ff4229840d0782164c3d6824f10ee1f741c4839c89371adc28e439d936e05640ae815f05be013c1ce448d8cea016416f446d92a2255c1574415870e27221d7c3d708a60f644da862f030e156c25e83af0e06022433a817300b209cc172440d937a1664229826e81df03ac07786a6877b11b441942e783960b9c12243af87ae07cc22983ae877706340ba43b387e604a41fe43af849e12f2074c08901d10b9e30b83f2855b02c4000862d0bf2183c17341ab892e128418489b902b205740af8167030a06ac250816702be05740c284a7055906ae0d589810942166c4de84a70fde0ebc1d8c8ad0a390ebe0a8895b127226d405f851d136e18cc309805705da0b9416f8541027e0e1c1bf83d904e6028415e82a30aee095c11b83ae83570fcc0d5848a875f04142d386de855b166c4de851d0b9a11944db827900ae22b417282df055a0e1c1bf89b5089e18cc461854105d90db604b8218865f093c38b42f9936e015c16f42ed8c1e09120f5c613048906960f588bf034a2fe2173c4f90a690b364ad8338854b283c0f8427989c21032138c9bf050a12aa137c3ad0b3509b63d9819a84cf359c1d587aa84c71fc416c42618aa6358a12fc76502e5081e4df852714ce081a128cd070f9e3422123c66510f107ae0d28bfa8233005408c41c982161ecc071412789c2049a0cdc00d03350476161811c83471fdc31d4145876205120cac0910345063e23785da823b0ebc374405580aa00d208cc3b30dd101863eb8981105d01161b6832f0ce900b62df85b9093e300460985e716aa02fc59581d10b22303460f862908de123c022885910c20e2466e834f00d60184011802103921fbc68f8e211ade12847078b4101120a8c1178063015200f46a28849012e0b341278243184e26d45e28c5118661ca42b885cb0b9a06f44db8cf31892178c605863f00ae31742f58c1b01fe099c1368c2f0e9a0bb413c861b188a33a462c8cff04a2191c1388ce50a0233ec6948d13097e349c32c8d3f0cca35446b38d790e761564336802d1bc604643b6876b1a620b3a016cd6f0fde347c2808d2919e6337430d8ce519f6344c6938d3f1aa2359c6bc873b0ab204d42478e210942383c24d802d19ba38841e4891908661ee42af80e31bc60be4697831f1a6100b608e8d2f1a620a1418f80df0abe00b401587b902b7114c2d0411d9bc60b3a08cc81d0d421c5a031c10113c2040a022ccdd039216e424f8c011826179c5ec824700c201144da818f181a307c314857b178a08145f08bf51816306c61a85490c5618fc16681eb16aa0e241a7806b004600843f78d1f1ade1284707848f137a141462885bf0b9e31745a08b2b04ce090c15184fb09da09e42f58c4519d209b462c825104e2339468085ef0c8e345c69484bf023233740e48c13093e30045ec824700c201144da818f181a307c2bd8bc5040a2f845fa8c0b183630d42a489bd18a23174133827919d216e403585cf16562d542df8b4109da311462c825104e2339468084fb0bd609b42f78d170bce18a4315863f0c8e1fbc68f8d29097e090c09f862f091a17342828135059a2164430834f091e38846b784a11c1e378c08e8a3d1232244c48e85b31b6219e43f78d1f136e014c1428d451a5e0abc69e819500c504766f18cdd0392304c6008bd9048e26d40c78c0d183e15ec5e2820517c22fd46058c1b186a15246288c5d04ce09e467485b900d62cac5aa8b4109da311462c825104e2339468084fb0bd609b42f78d170bce18a4315863f0c8e1fbc68f8d29097e18bc20a834f031238846b785930cee05d43ff881d0ece1f040ad89b70a36014c1428d451a5e047432c88b30cca36c433482ce82330f2c0818c270152351413786591a2619946938cf31a7e13ac6a88d3b1ace35346bc8d630e7635d42ac83bb0cda1cd46dd8de30392304c71086570b3a13bc6da868f1b62152c1e48433109d01164de849f102e212440a8389003614142df85cf0202040c04485630232039412f855f004e011413140638cb21994334806305f1086608089e30209063e2bd8bf88233008c00d84610a9d03a60118021003611842ff406b8046008408c404380861942031c5590d7d018624f845b093e01840f982cd1802304c2f385b9044e309c313806b16d208d411e823f178a08144da80631ab200ec0c487ef1a3e123c7108d6f0942383c62885cb039217342df85cf091a06f45aa8b411656074411787290b2215c42f18c0d181617ac60f8c1b04da30cc2a48c2f18ba31141338c5904f2094410c827119d6339c68086470cb60b9c1de838910b20404081874d00b227845ec825f0c5e15ec3ff82610dce1d5c35585131a2e14742858d29097e15bc405868901d219ec1528dc306f6)) (q (ReplayFast.packedGroup 6 0x1b7a061c7df130221fc02b828d04f20e24447859b0186156c22987b706e611f425e847f049e04f4179c62b0d7509e64c0887f0fbe0a3407e844705be169c3ad83110e6220ac430847d054e156c3df42639302077451980bf00ae1f7c15182630796086413c83890b4e1d6c41442eb833a082c175427b82120db2131c0bf054605cc1e58219030e0e242d3849b04c6147210bc6af0b9602fc251849309421f7c43f827b0e9a096438b824f1302085c12c874d0112042442487dd03ee018c1e683c5047e092c16586e30fce06a430983fa842f01e4179857f00fa18ac2d38217078a109c30a83fa85e71af413d825904ae1d3405f84a30926128427f850500ae01e417980790fbe260443f86af0b96173425182d30b2e0e2412587e70d8e184c3718431124a061c44745978b9a172c16986af05be1afc3ad862b113204fc2cb42f38d8a05cc179837f01f214bc03e83fd07f604f40d486c885e71b1435e825700ae111c15182f3020614bc10b83fa8d93012c0b746bf8d5e172c2e682d312fe0b7c0ce85cd017e1d6c09e889902de14740bd861303d6012c371891b0a8109ee43f85cb0b9a02fc02b87df04d609ec239842b049603fc3668b9c84f7141427f8493094602fc2e685cb0d920a3435e85cb00ae02fc2df84a3092613fc28286bf0d8a260443f86af0926015c3ef82a302e603fc082818707120dfc12585a7105e1f9c41482a70eb617cc23f83fd05da01a4297893504f51b360ce820b04391b264c0887f0d5e015c3ef808902120294082838906fe092c2d3803d0fce20a43ad86c707fa14bc1e281fd848607f2363c2d30a8207aa362c149080e0fea135c6af09f209aa13dc24304f51afe4c086af0d8a28cc43f85cb017e1f7c151817301fe1afc23d46c58d8a007409d845b124a13c2362c87f0b9602fc3ef82a302e603fc08286bf830e0e2412585a70fce126e2e585cd0fbe0b4c4be82d905aa126c15386078c0e10c235ec19d041611fa35dc5c307e228b2356c44f08960f34461845a8c1719644f7860a87771bec1dd89248d532d041d746a78eee1ee2133cdb10cba354c133456391c2158c427426790a2099a352c76101c1081e27c82068d47263c30d890b0bea061c4cb426784ce152a34dc5a700c5054616981508d3324b4485467b9ace217433d8d508a6b18e429a4695948e1b92347c5190a2e05c22fbc18b08f9163e2c785f68caf256c32b468b914615c2344c47d0f6d1a1e2e685cb0a3a146430cc76f0f1911b6236861884d7256c1354685984e178a33fc1d10ba919ee67f8a088cef3514346466d9a5e07b667f8d150c9e19640f6411f96d6047c5b4466989ae16d20f6ccfb13da274c6a881ec8ccb242c69782ce843f36dc6e38ddd0b8206e44f8821f036e196e2de8bb68bbf337447085de8caf22840a845d19826306c2ee85d08ca32dcc4e946458306147227dcc130a36242c49d84fa882b10546eb44ef86f636c44f786450cba13ba322c37b1c1e13944f8821f07b617046ed8dcb0f560eac4d3463f90e614b66e5837b1bb61a0c263426d8026005413642ad81821acc156446d92ba14b20d2c1a512a506f606481bc888326dc1c4844084df09bc4de4119802204620dac75b036901ce039846c873b0e742d9437d9aa20df231dc41d083e0a8a316c0ab0545168e3b085a313910fde08583f68c57078404181f28c53020c30e460b9aa216b2301c2a301fd17fe4c688b489f713ec47b45ad90a2359c2d645338a66220a2e7c583131e22342e745f7907616c22bac9591b8615d22f5c74d0e2d177e67285de8bcf0eac3d585588bbf33ec4e945db88060f622e8c5b313b107b66b38d3907563534292884503d909466838d0904a21f2c4e541b7836e25622e7c5b911c11036206898e8b8f25144ae8d3d0c16354410f8d670c8a25622d9cc1d0b6517164418c1d18b216ce61389368b5b0eac33787ab1b96376c263c5c1098d142e28588f68b47095c07f459d8ec211ea2cbc1eb0a39164615182188b07337426545718ed61e321f6c13507d915be35982ec8a8b196442844ef90a219ba0a6c7d702990f6e1ed8958835724a449581aa837b24a449581bc83db24ac4398544839f24a40e7891510f613bc36281ed0d8e17446b844c5925613122acc92b0b390b3e4958929059d11360e789150899153e48a81cf0e51152e49585448a67073c2e2422f839e08ba298c929039e245443d854a8a37073c4b94513839e1d52285c1cf0b8d13ee0e7875284cb073c13241d1839e0742276c9150bcd032648a80c912bd13ae4df84b3142612aa265c9151252073c47444c792560f8c2cb44bf92b6023c4dc44b182920ffa236c005014205ca223c441136d10566e388f886fb359c1be440d8c36242a1d7c1cf120d0e9e0b887c70a3504ae09a812a85530aa40e7439d983a30bc4ec437d8756180a1b0c453088d06663a5892303310b9e034821c83eb04ec0fa42a983a22d5214cc1730516108a13dc0df01ca22242d141bd90f630843118c33037a057c1b0426b8fd609ea0f4c15307fd06ae6728d0102ce191c694826b1a7a19646a888511ace19bc1d585330a61059e680850082bf152436640ef874e26f204ec1850a3a057c4de84a1030a059c253849701de26d40ae826f093602440d5809c839718743ff41ab827e07a41e083fc829b256c2fb40ef936a) (ReplayFast.packedGroup 6 0x30843118cdd13ea21fc6b784ff0a0a0e8402b80c31c1e0e241bf824b0f4202fc6f1851d0306065403d887f0fa60e246f180bf06fe1af46798c5116aa074423781a501922d0408886891842188c66e89f51ade13fc28285531a8a0e8402b80c31c1e114c22583cf178a24b46d8854f183a30d42a489d710ba33fc32381b519ba01ec6288b5503a211bc0d28b4102221a246108bc50a9e307461a854913ae2174064862313ea33cc67f8647079e36c4282837f09fe112c4968de30d7a35bc2a98d450186383c0ee8c270b6626ac672850119f6193c32c8851056a077424886b108960efc43f87d304961e8428e80bf06fe13fc28283a105ae0ff43078989035e169c3a186da835f1a641ff8411054606bc10c42b59a0e274c4f78d511ace0eac3d585591b6a21046b18d4d1a76263c30d82b4836b0c044c681b505130ae41b641b58aee1a6412185a7116a20bc41d86ad0eb616cc17289ab0ca21404697864f0a8a13aa0cac5a102f62f142a78c1d186a15244eb885d19fe191c0ca87a10a3a060c6798cdd0aa635140f081dd092205bc61385b3027a0a1c4d58d2f19ca14044bc8cfb13da19646a88d67075614942588db10f56156432541958602263432482e5017e1e8428e8183071226343248b5503a211bc0d28b4102221a246108bc50a9e307461a854913ae2174064862313ea33cc67f86470b961a841bf87d30aa635141bd84d709c216cc22b89ab19ca140467d864f0cb215d42d380f102c222d4417883b0b1e154c6a282871a5e27b46a88d670756149434785cb0d4214743e983c70bee0fe40da86170f12106417f88b305120652347cdb111ca1eac2ac8db51082358c6a68d3913a6213c47082431091163e0b7808301021a3c41d887f078e24642fb85f907f2185c0a484190db605cc45987030e8e1cfc0c3858b0b26163c0ba468f91ca05cc17b80690d1e27222bac0bf0aa63514301869902de203c14389d31a5e27bc69c8d511a9a359c6b183ab1082149443985590ce236d42728db1142e17dc2ba468f848603922c7c69101e912c61e385f707f9045e08b82570352163a08bc105021a0a8c08b84b08b1f14bc1ff44eb98a235bc2a98d45184e16cc4d583bd859e0ad6485892e82d70ad415c816a80f70e84061828d0fa621fc03d872b0aba13ac0ac83210b1e102435d859b0c6e07842298391097a16d43db8373131a11f4153817508820ef2275c55d0e5621fc3e983a100ae030c14684ab03c2166c22984090d761edc31b813d050e0e4435f82e480f71f4c1d08057018613ac0ac83210d7a0a3c14883150626078403d80770b6a1b3c1d0838706fe166c227844b0d321a3a367c0fd0206097412b810f09ae15dc13744eb99ba31445aa81d108de06941d08bc5062230845a081110a9e307461a854913ae2174064862313ea015c0618e0f09d612ac61385b303c226ac67281670d9233cc67d8d6f0aa6351468086470c9e19641c3837f1bc61aec2cd8287089e0f3c6978db113da21446a88d6707561eac262864b9b6a21046b18d4d1a72192c49746c985be04f435d46bf8b1e11f234cc7611392095c10c468f875a19a2344c31117890bd602b880705ea168a208c4d7029210441ff46879bc617022fbc9eb0b961f9c2fb4651851a0cac047859689fb13fc518850500ae092c3e087b905c6201c2af82f50b46135c18081df03c213f40b7464b99ba274c4fe880f0d3112de25b84bc807f157c01f46498eb604f445a816f0b4e180e0f0807c8bef1f4c4f5868689bf093c381853d01c215b415187b70b32062c37784de8b2f03842b682a30bee1eda24dc375052a0de2218c5cd0b961a3a1f6c2d71a0e1942105c19d04160b921d4c2a70ab61eda1cfc75b05c90db61e6845a83d313840f44311831e15ec4ea40c3874218bc06142f385a61e32173c87f0fce092a131c2eb0c0507f609d845b01420f72061c5bf017e015c3ef887f0d5e030c2398877071207f43a682590e2e093c4c086cd029e15fc0f080830eca07dc151806301ca00f410b41fd90fe1f7c061847310ee0e242e585cd017e015c14680fd014a03fc2d3810f021a09ac3668263054607f42e585cd130211cc35787df05a61e3428e81830c2615fc36f81e104761b1a0fec6c509ba07f4472421782e609e43ad82e6829f05e40ef814f07d907f626b857681871abc05f821700ae1f7c061874d04b21c5c127898105e6172c2e687df1302093c357887f00ae0a341698311071221dc29e859b0fce114c1e6861303d618ac21886490d761edc09e81fc862321fc2e6828d088e0b7c3ad87311132147430981eb0862192c324868885e70bcc12b825d06fe0fc42cd81a9077e15dc26b83fa85e70b7c179813d0212018c04986ba85e71af402b82df0eb604f413c813b05e509e6151817300c6061c2d3845f106e20aa0fec47d08fd030e43f85cb017e085c02b87df130209e40448109014a08641c4837f070e169c01e88771052166c3f3875b077e0f340fe86af0b96173416980c30c2610c20fec3fd09ae12640fe857684f3085c2e585cd017e09ac3ef86bd1302015c13182790316007409d80c30d8a135c26e88e509060524227844b07f21d843ad80ff04320e241d4427993021abc43f85cb017e1f7c151817301fe08640c383890b4e21dc417859b0fce20ec1538453028617cc3028703073e))))) (q (q (q (ReplayFast.packedGroup 6 0x112c227826712fa065447386b70d7211943f3878c84cf0fc40bc805700c2054c09e83fb0d761ecc26d84e3013216720d0c595075101860a983f8800702fc00c89bf0fae018402b82df0eb62604357858712b6030c47380ef0006065645583b08007000c082c45302b60414521400398a2000c43f801900ae018417589bf13021abc3eb858712b6030c2238165051a0b7c3ad8de319e635bc3988cdd16aa074423781a51b62309c2a98d451c1a370c1bd8743032a023c0448d2f04f21a240d081bc835708e422d41a1831623020b2c2bf02c9041602b82eb0e86239413c82a30a41018666e8019137e26043578c1309da2d540e8846f034a307c3118c2718660e243eb887f0b7e1a240af89f7183630bc2c3895b0b961734231837b1b86378c35e8cf3017e35bc1bf83870006015c6d888e701de154c6a28e0d18a2275c42e8cff0c8e018419582bf06ea14341bb850e80c3051c6978331100a0a84030847f0b4e167c0d0845311ca0a8c08282ff01c10686198828d0ca20654121824d0e9a14bc10c83f902920a8a0a3ccf3037a25e41168659132e2144622866f1356139428085c6800700644df89810d5e239c0778a4510fe015c3eb8111028e309c00c89bf13021abc6098b5503a211bc0d28c1f1866239c07787d70b0e256c5e2831102be13b43118cdd13ee291443f8db10aa63514706828d07120e1c1bf8d6f10ee16fc05f85cd0b9633cc35e80031bc6166c5a0846302e2314422783bf0896153c6e1838d13ae374c49685b30bc621744d5890b19fe33940d589fd0c36191c2808d2f13de193c195833104ce137c69d858d0ca6263a0a3ca6d05d6030c39884470b361b2422781650172020c02b82eb051a21fc53681950e9a03ec13185a7031622d40a38860832b0e5438b824f0b2d0596195827d09360a3a0accdc306f615ca0a3c87f0fa61f0443b8389088229b4398847c822f290421940c3827a0b7a00cc5bf017e015c00c87d308e621fc43b83890d9a28e40a383a10186045c21581590032045c6f1887f0fa610ac27f850516aa07443448c51051a11cc361805710ee0e243668cf31ade28e416481470742030c247819513d2020403e85a7056a341c10e898d0eb620ac3e98731051a21fc361857919ba0fbc6e187430342062c472891902c9068613c870d0fa61cc45aa81d108de06946108c271866057c4eb885d0192188c4fa8cff0c8e345432785cb0b9a154c146827902e61c14355818718260e9c2fa8175183630bc62289ab19ca33ec4e984ef07a6246445c845b0df61b740a08592832b0e840b7814e82b30c04190828f05220c54189807702060a8c36285f703f9045e62881111682015c00c87d308e621fc43b83890d9a28e40a383a116aa030c707828d095628d42da828f05220c54189817d00ee03ec081825904ba095c084810f02160a8c66e899703a211bc0d286891842309c6198c4913ae2174064862313ea1f4c6798cff0c8e34bc239887f10ee0e246b78a390aa635141d08de3022e04ec43f87d308e60b440ac85770572116a0acc2e10352120c47283f912321a2c4f585290f71045e683821d07de07b467289ab178a153c1ce4019803216fa04dc40108061a6203dcdd31baa106c2108698803301ec3e983a100ae1af40ca81590642123c14782930522006418a8313017201dc17e8b5503a22d04088868918a22f142a7809b1356174204dc5531a8a06541908d2f19ba01ec6288b5503a211bc0d28b4102221a2461087d310fe092c1d0848f093e056435e828f05220c5418980b900ee0dfc0be82e700ae115c1c48de305120b2c5e2854f183a30d42a489d710ba032431189f519e633fc32389790cb218cc14a837909fe0dd40418d6f0a0a030c7078ce50a0233ec4f68d511ace0eac292809b0aa6351440789d31a7235346b1884110e615646da8db1078e17dc25883fb05ae0684233409b8d320bbc04d837f00ae0b5c08b409b85ca1d6c214852f013608e452082a300ca086417fc24f0bd50bf616f82e302061d6c087810b0546062c36289890e6211f417e844b11ca17da144cd2f19e631445aa81d108de06940648b4102221a24610862313ea35bc27f85050aa635140618e0f08960f3c5e2892d1b62153c60e8c350a92275c42e8cff0c8e25e432c88510d5a06be69784ea832b0e8414485a10742030c707807b0fa606540d78301131a015c16f813d19e631445aa81d108de06940648b4102221a24610862319ba27d443f855302f605e40b78bc50f6627a42a78649184e16cc60e8c331356152467289d719f6217467f81670c8e193c02b82df027a05e46f187b307420c041718d6f09fe141414684d707de0bd46e18d0913a613bc48c84fd10c10a261d080c31c1e01ec0ca81af0602015c16f813d05c613fc282845308960a243d9814e851321fc02b82ff0abe06d414442ff851a1edc15ac2f509ad06d62d1876104fa037a0d7c05705be04f417186bd19e631445aa81d108de06940648b4102221a24610862319ba27d46b784ff0a0a154c6a283a103be07840ee84910f6605bc613817b006a012c6198bc50abe057c2a789d70b6621744d58cff0a02191c32786590b42265c43f85531a8a0a3422983bf079e1edc6f18db105ea21445208433065234bc1de419580f61f4c35e8cf318a22d540e8846f034a03245a081110d12) (q (ReplayFast.packedGroup 6 0xd631781a1028200d445c88b1034e093c45b88b30742000c05f85cb0e06173428c85a107860f4409387d3093a07c40f98491062a0ff41fd804b0536185c16b8925148e1b8a0d0c035034205042df8035117222c40d38d450aa631446098b41055211bc0d28c1f16aa04443448c1b186a15244eb8bc50a9e17444d5886709da188c2918cf319fe191c280864f0cb2093c00183a102f61f4c45988b7093a22bc6ea88b11826172c38185cd062a146430e8dc30792049c61385e30b9602fc3e98cf31c1e154c6a28de302f205ec6288d6f0742000c66e8ce519f6297c4f78d511ace0eac292866f09ca285c1ed85c11bb6372c43988411ac6353469c8d2f042e0a4c180811905ce2634521838f0aca1b6a0d3c7170cbe164a0a0c409006a05040d0c8a7115214720a0c003074205ec01a85cb0b9a166c28c81ed078627440d3829d092a0ff201ac91905fe015c12582e50342383c62884ff0a0a0e846a28035091e127c6098b5503a211bc0d28c1f0e562d040888689183630d42a489d719ba217427686230a4633cc67f86470aa6093c6b78de30b422f141e8854f0c3a174404789ab1a5e339428089ed12f233ec32e82a4806b0e8417281a106421f4c43f8777017e172c2d083d10c521874048808f093a11c446387d310fe1ddc02b83a10006053c08c816f09fa00d43f3855f0d3a1edc2cc81410645092e38b85cb0b9a199c34e851d0a7621fc3f38517049629b2191c373054d0c8624887d310fe1ddc1d08003017e172c18a85f70022168427e83c30fce19ac1fd41a183421f4c2e587170e9a02fc02b832105fa0b9c333869c86430b940d0800302f60c541d08301131a1f4c43f87770b9602fc08c8a4309fa180c43087e70b4e17e434e882f0682164c0a082a683430b946288b5503a22f14188872b168204442a785d11356304c23781a5183e306c61a854913ae219c6798cff0a0213b431185230c8e193c2a98d450cb2383c190824f1bc605e40bd8d6f09fe14141d08cdd19ca33ec0d0848f050a34bc4f682a59aa2359c1d58525064617da0d0c5f706420e84180898d0fa621fc3bb824f02f2015c001811914861ecc0be86030c5613f42d383c90fce1a7430b860507f21d6c15288b507120682191cdc30d8a0dec33784e5142e0f6c2e08ddb1b9621cc4208d631a9a34e44e989c1045a158c47082a31482022444d432182f6000c18ac49f0627274408c42e585ca0bfe3ef855485cb10241d0800302f60b940f6c3a102f605e41388d2f18262d540e8846f034a307c5e28311183630d42a48c5113ae16fc5a081110a9e17444d5886709da188c2918d6f19e633fc323859b19ba33941d085531a8a16d4707844f07a2116c6f185f7057207b426e884f048608cc2b142fd81f60b7c03b815d14850b964e881850a3a1a744f58617034e0a7424a83f285c302ec01a42d78d8a0ff41fd829b0c2e05cc372808909d10b2e3ef8656857f274413842a590560a564c68300834320ec0d042938fa6015c43f82df053a29b405f8a3102f6290c4e8828504da13f418085a710c217fa147cc1319e633fc3238cdd19ca140467d864f0cb221443378bc509ca153c50b85e307b6297c14740d38e5a034a148c387118506a612b8109021e042c241857705c20f840d4813b07f20a2614d82a2842f0a141918790803326fc14f801880eb03d403a85f30d22164a0d3c9bf023200620b5c8a30c31051e2398654819f093c14840759072033a00cc9d10955000e1cc8019000611cc4df87df10fe21dc2e685cb0aa635142df82a908de069406486891842188c1c480570d9a33cc05f8cdd1ade38341038c270d5e1ccc42a846302ca26046198dc31b62057c6f18c1306f627dc60d8c2f034e304c3ef898100ae1b34041807508e6081c61382a908de1a2460d8c2f19ba06940648c210c4630cc0af89f706f636c46e185531a8a015c3668cf31ade0a343a68c5113ae217467f8647028e34bc195816b10fe018c06f80930abe085c3dc845311c901d607e80ff00ea0a8c3b2827d849e13220d3c57f0306147462883b913ae217467f8647028e34bc402882d0b4e03f4081816b84ae0974151810f02921b14472813b0aee069c0b5420780ae096410380fd013215fa06bc0d901ad084e4be84d8840f0764095419d811202da06bc0d703e105964df895b040d000e317800281a7222c144400380060e62067c835054e156c25b400384fa000c00c89bf0fae0a3402b8259033a25f443f86bd042603f406182df088e169c04c8a430eb605940ad85a1105a0f3441d8515017600d41e580d3019e032c2cb419d8006006466e8295003226fc2a98d4512b636c46f18bc5033a0a4a14acbc5033a378c4df87d710fe154c6a2824b0b9a172c3d082e708ca149c4548db105273144030421390fe26fc12585cd0b961e84169846509b106760ce825900ae03f406184470132025c521806f02e61b141098a3280c32d540e8846f034a304c60f8311183630d42a489d710ba032431189f519e633fc3238d6f06f6370c08882591c1a16fc05f8b4104f6153c2e889ab19ca140467d864f0cb2214433784e5142e0f6c2e08ddb1b961eac1d58d671aa227bc1f689d300c2101c4704291854a1872147c9ef06f9067610d819d00c10a264ab858a84fb000c1cc887f0032099e4df87d7051a29142a1859b077e) (ReplayFast.packedGroup 6 0xc4460d8c350a9204442a785d111de2174064862313ea33cc67f8647135633940b3864f0cb221440c1838706fe24b405f828502de34bc0ae82cf08fe242c2f18c2704f607a40378482813f067c1ec407b99ba2d540e8846f034a304c60f8bc50622306c61a85490222153c2e888ef10ba26ac0c180c90c4627d41c3837f125a02fc2a98d4500ae36c434c807b034e0f6409f813b01ae34bc142831b05c210cc2af8229048216346138703051e370c4c4809e81af36c45aa81d108de06940648c1f0c4627d46798cff0c8e33940b3864f0cb2214402b82cf1216178c613847b051207a201ec0bf074200f400c85a0807b000c1d0803500ae00f406b85050196026c27f844709ce0b7c6b780d19bc633746288b5503a211bc0d28c13183e2f141888c1b186a15244eb885d0192188c4fa8cf319fe191c2d3875b022236c42a980751a8a1d3412c8c270b7e30bc5a08c450a9e26ac2f18ce50a02242c32789fd0cb227bc4288d511ace0eac3d580d1131226046e18e0f0a5903463e9882d116a1cc436582a710c2034204dc0fd00c6095c087810b054604ec1eb83d9013615da06bc0190811034623e8546819729c4223403d90fe00641d0815b16aa074423781a50192304c60f862318a235bc0888057006a36c4001838906fe0e1c6a285530fa621dc67980bf0b7e172c6f184090b421e843f38b41178a13fc2258cdd0d42153c188892d13ea30742e88c350a9223bc4d5885d19ca33fc0b386470c9e196442880cb0b4e03e4068804b05c2157c01e83d9027e166406b875b106220ec41b86d881af21fc1d083890fa600640ad8057000616842e588770fce1e8435080351ade31442df8de3081213fc2258cdd0196169c07c80d105c2157c6a28553017e2d545e281111682153c1c3837f125a074418885d1135633cc23781a51826307c60e8c350a9223bc42e8cff1b6233940b380c90c4627d4323864f0cb22144025803d07b204fc2c68703049e04ec23f80f30b4e09ec06b884881e705cc17887b70b4e03cc0ee80d681e703cc249821681e7383c180898d044220bc40081ae81af1244307812107f900f66b78057078203cc6098089007609ec054803d0946309c06b8e0f0bc60cfc33240f381a605cc13980ab08fd034e098812903650346068818302de274404189e9052622d43ad81ed0ffd0346008829f0495032e6d885531a8a2d540e8846f034a304c60f8bc5062204445a0854f183a30d42a485d111de21744d58ce502ce032431189f519e633fc323864f0cb2214467d838706fe24b40c180bf00ae180c34c811902de012c170855f01360f6409f813b0b1a093c065809b05de33cc6728cfb0aa635141c3837f071236c412c80f3184e178c4858a5f0c3627bc6a88d6707561eac0688e0f0926085c4c0875b106620f4297829b022d03466d88559059e36d46978841011e358c0708d4d064e34ec4c789c111c2290405b40cb8432042415180d1019623844e989ef1aa2359c1d587ab01a634bc69c8d4d1ac621046da85591c1e124c14040d3868e0cfa04dc41f057a0aec20e82a3033a05ca00cc09b003205ec31b8057088e0b7c05f815d014e0bf452189d10e9a020c03b871700c6093c306409b870e0dfc0bc817b00320a146978b5503a211bc0d28c13183e2f141888c1b186a152408885bf1682153c2e888ef18a226ac43380c90c46148c00183a10aa635146b780351b6233cc6f180bf19fe191c280864f13da19646a888511ace0eac3d580d309fe10b4250849f07be383c0fe82cf0ab236d44208d631a9a34e404d80f900ee290c0ae847f056224b448585e3184e09ec2ef409b870e0dfc04d40d3806a36c46b783a102f605e42a98d4518a22d540e88bc5062204442df8b410a9e17444d5846f034a304c60f8c1b186a1524477886719e633fc28080c90c46148c323864f0cb221446f1838706fe00641428d2f0b36112c227892d052e01dc0698a42852f000c1d0817b02f21f4c6798c5116aa07445e28311022216fc5a0854f0ba226ac1c4859b19ba339467d844f070e0dfc225892d006a36c46b785531a8a00641428d2f08de06946098c1f183630d42a488ef10ce33fc28089ed1aa2359c1d587ab0192188c29186470c9e1964428887f10ee172c3f380bf1bc618dc34c81ad0432042406989d1034e0f6409f813b054623844e98d391a9a358c4208db50ab2383c24b82818536085e17688ad07f9069e1e082bd08b5034e2a98d45013a383c167890b08761a1204fc6130dc5006604f83a1000600d400c842d07be02fc223827300ae085a04fc37f0742000c01a8019085a0f5c1ef809f09fe14142df80bf034e0e2400183a102f6169c12580f1017e0dfc00183a10eb6034c121852e81a711fc14082731486034c041817300d20392125c2931169069e0d682190496069a149c98d13020c04189424b882e0a8a00cc0bf00060064223805705be029c01a8217835a01d2069c17902f6290c53c4075874203fc052810b054604ec2664019800600d41bf838710fe0e840bd80bf0fa60e242cd844b089e06b40d385a710ee172c3f38a450c6e1bc445a882f0eb6006414f80d31486274404189e903da1c5c3a3873f00e907b6381861d0db60f0430b861307f1069e1d0860304321a645218281052e0a8c09d841f07b1068609d823b03e1050602b85eb01fd))) (q (q (ReplayFast.packedGroup 6 0x6ac3ad887f0fce21dc402813500720574413803c835720944a641a9899226d201cc9b703ca15fc0ae8038834f26d42e5851d033f1a841764017850e005c00a84a1146226dc2bf86e8833b0dbc19c41658d7a0cf411881b108fd05763f58600828f09b40f285a70e86104a0a0c6cb08a205d4416877f007904c630885348253306c61a815e824f2d540888512810f003414280870b5104862d380fa823326fc35785ec822b1abc2c440f3890614bc0268257022a03fa069cb4116aa044427d40ab9b8618fa038c2a908de2f844ea85d512ca1744609851b0a66179201cc3b307fa0ba416f803904e6055201ec981082620b430b80198eb60fca001c39900320b0c16480710b96173401e82d30fbe051c1c481bb13a21abc1658057017e11cc00185710d4214740c181eb0d8e15fc09f862907b2050405082a304e602ac10e4071807a00643ef8147071216fc23982070d5e309c1bd8dc316aa074423781a516821a2402b85cd0b9602fc43f8d6f000635142a9826b1122224c4c08db1099e01c41038981099e36c467985531a8a309c1bd8dc30fbe337460984ed16aa074423781a5183e188c0888689183630d42a489f700ae35bc239814f18a215fc4eb885d19fe2f14323854f0ba2178c4d58ce50a0233ec3278a5f0cb227bc4288d510cde359c1d587ab1b96376c07980d300c603fc049874d00f608743ad829b04f103ce6d8855310fe337468486c30ee203cc485861b131e34ec6a68d63108236d408bc15904d206e406bca17036e378c2de40719c1a161c4ab89511bc61ffc67980bf19ba093c38f88d304a2314448981bd1a5e023c40486c301ae1ee201ec03d023201c203ac1350afd01c600180190b9a26fc3e981470712081c2fb80bf10fe11cc0a784cf0afe045c386881d00e201d208bc9890032051c1c480570b9602fc43f84730ff61c2c08b86a082331c0c382824f0032000c16489bf0fa6051c1c4803d040e262444988910bee0b0c4e88057017e21fc239814f099e15fc041862903ee04fc08c87030e0a296c4c48057017e07ac30988db11ae234436d86e314ae169c380806311a6042c0698913086e1a5c1dd41198a3a045e3b585710d862374069869b0db500f600c8003059217342df89bf0fa6051c1c48cdd18262d540e8846f034a307c0888b410d12306c61a854918a2275c42e82c313a2383c276862313ee02fc43f8d6f08e6370c6a28553007a309c6798cff0c8e053c2bf8bc50a9e17442f189ab19ca33ec52f8117049e090c12681190e1a20743b586c300e21b14203813b09ae13741f0884f0856378c138866c823300642df80bf137e1f4c0a383891b86154c6288c13058600f46138b4116aa04445e2854f0bc6074434485d1135633cc66e8ce519f6297c08b8077849e1ffa038c2c3059226fc4e8805710fe11cc0698063012601dc03d83010956087421583e507be2464353851f0abe024c03b80710529045e66e8c1316aa074423781a5183e04445a08689183630d42a489bf18a2275c42e84ed0c4627dc6798cff0c8e0b0c16489d1029e15fc0418bc50a9e17444d585010c9e015c43f8d6f08e61d9408b877712321a9c06b87c0822f378c27740d78abe0394069c109054601ec14d821c807b015c0a983cb07ee096409384e10fb2042407e803d02e501c602b807b043a1d6c14d873102e60a8c03180710b4e071c2bc84690b250186241829b07f900f604c8a4301a500661cc85cd0b9600644df8117003203e462880bf00ae035c2a9825904f6351466e80031b6200f400c8de3178a018201ec3cb07ee00f4086810f090604ec36283df0bb6138c2bb411785a601bc2328781113103e64df87df12b6215206bc0190b9a26fc3ef85cb0d5e118c1bd8dc302ca36c46138c1316aa074423781a5183e16fc0888b410d12306c61a854909da188c66e89f71ade38346a2855319e6378c5e2854f0ba2178c477885d19fe191c62880d681e716e42fa81870a56108a06bccf319ba26ac672850119f6193c52f860a81a304ec0f840cb89060a6c1fc406f937e0b4c109403d81fe032c151401980321aac03786b110fe115c01e87e310ee02fc28e876b0812141427f838900ae00b436182e300f60bd409d81aa813f04d422d407b85f617f203ac76b0d8501be01e817900ae1f8c00c83a1000601bc06582df02ba1ecc52182fd00ee097404d80630bee0a8c36284d7091e06a201ec019007a1f4c037c87f0712115c43b403d888e0e8443f86b10d5e115c35583010956147405f850509fe1dac15a86c2806b105c20e8760803302fc01e807b00ee01bc00c8d6f00ae00d41d08003088e0b7c065815d00ea1d3412e840909fe127c27380d10c3e18940fe871702de093c025884902e501ee0378057006a0e8400180fd04ba02fc065809a80df00f41c3837f07121f8c00c8c511ade015c01a83a10006056c43f88771bc610242d080bf0b7e172c3d084ff0942123c24f844b16820b9c3508e0f00f6169c037804b05c2157c04f829b031a11fc13983d907fa04fc16a859910761b6204fc09f049e090c2c685771482150204fc84902e604ec04f406f807a000c1d080351ade314400c815b0fc60e246f185a1081213fc247849f089616fc5a085cb05ce21fc43b87a10d421284707807b00ee03e46d885531a8a33745aa81d108de06946098c1f178a) (ReplayFast.packedGroup 6 0x1b6a0d4c9bd0592170a0d3c0031369067e2a789b4833b06941028bc482ff26d431b817e826302c4098419b8d7626f205ac0b505e5021e0f08086829f0ed40a741918cd226fa0b0c7d50ae105361da81e30ba5051e34a86e282431d34090414590fa06420a0c55f01b904e623285f0823318c46b18d650aa634c43464115822a26fa08bc96312d2272a07bc9d1023103ce4be88328157183c17686410ce5028e0848474810b0a1c1ec407f83ba230c0fc404f953e26fa00fce0d015621cc25c87e50ab1006e6a9866310a219bc2728a1707b6170454c401993aa2a12002c6af0b9a001400080b509ed00160028cdd1bc60d3c6a28c51178a00645ec89b50af618bc2df8b4116aa04442a7807119e608140d28be113aa308460e8c350a92275c4338cff0a02034c38d89ef1aa2359c06486230a46191c32786591ade0eac2928c130b72022425184ff0a0a007c01180210036128c0aa8743065d007e61384c91302160c1278d3b03ee353411f8235047a358c278884f1082370c4398dcb0d06021410f4005936a128c00f82d3009e023c002813f0071013e6a28c51178a00645ec89b50af616fc5a08b550222153c0388cf3040a06945f089d51842307461a854913ae219c67f85010192188c29186470c9e128c6b789b91a5e154c0a689ed0cba36c40698d5110a21c6c6b38d39075635343d58d63108236d46e682830d060dec6f185c10372285c0db85bd1bae0fac401868d00ce28cc3a1804e80cf26dc67988e1131e1c5200fcd4518a22f1400c8bd9136a15ec2df8b4116aa04442a7807119e608140d28be113aa308460e8c350a92275c4338cff0a02032431185230c8e193c6b78dc309f61c6c4f78d510cc6028c6288bc500322f644da857b0b7e2d045aa81110a9e01c46798205034a2f844ea8c21183a30d42a489d710ce33fc280801f184e13ec38d89ef0192188c29186470c9e35146a88663182602fc264824f136e370c24984a31ade13fc2828a31011e052c3b2813f11c2001427c8db11bc60dec03088510cde17ec0328cdd00d2019c1b7861b08ce173c4968d3b0a6235346b28d6910820eac4398dcb00fe087a051c9b91a5e154c1358d391ace36c46a683ab110a0dec6b187ab0cde02564208dcb1b6a376c08b40858a6201fe40181cf00f3154c698401f936e28c4249811b00c216fc00f8079094612844f4857f00fe023c37587b3012901fe1bd8dc31a8a31445e2801917b226d42bd85bf16822d54088854f00e233cc10281a517c227546108c1d186a15244eb886719fe140406486230a46191c3278d6f137234bc2a989ed0cba35446b383ab0a4a19bc069871b1a7235346b1884110e6372c6f1837b1bb617040dc8a17036e16f413587e502b101860308172809f169411d8a2a803326d400c89b9033d00f60db83eb0cb5006601e817d0fd6128424984a31462173405f819b00fe02144c081e50b4e1abc027838901ee20a40b0882f0eb626dc1bf8019146226d43f5819f0942124c25184ff0a0a04e40798141000a15041c980a3047605d43cf8337030e21dc0b984730415006636f8617028a00640b8414185a614bc1fe40f3848608dc0fb40a38a7e15041c981a71249013e01e84a1010a1abc251804f0c2e051a027c03d0942021435784a3009e05140a3404f894600f405f819b0b4e26042e6817d0fd6124c51881710032128c01e85bf136e26d400188610942021405f807f0b9a05f400a849309fe141451881710c42068c02782d30fb20fec3628141033a03ca027c4a10926128c27f8505146200140d4813f0a820a34051804e828b0e3c1c0800480330b644148018807b00f409a84a3028900f604784a10b7e06ac4db857f02ca15fc4da84a1094628c42648039049e02fc01e81f705461a4c375816f148600dc2d08173079a26520d5c9b5033f000c4db414b849e02be04781f2800b023c002404f87ae0f6419a844b057a0dbc4e44005800a26d425180398c3a132200bc25904f500164da84a3002e00144db4017811e00f2002c039094216fc04780af066a22244da86af009e005c3f585cb000a0e2443b87a10fce067a002c08f0942124c2518a310282008c00281b102ca01e41fe857f03ca1e3c1364141817e2604357808f0fd626d424984a3146213243a1824f102e280c0b98095030e0fdc136814b0b4e05020d3c18708a102be05f85bf009e02b415189b5064a023c070827c809f023c01c80170fd626d4250849314620cf419c88890d5e06bc4c086af0942023c19c8889136e0cf414689b5092628c41c4804f0312042407481ab08e60b2453d85cd0b96060c05781a6835706ac3d98a7b00a6098c17181030e9a169c365886108fa1b0a0d7c8770b961e843f386a1048a07ac30b83c507f506ae14689b50306036c057815b0a8621840d4c5cb034f147431083a6809f0e244c086af136e0a343f589b50942124c2518a3100f21ecc0d484730afe1b0c0f2826d00f6169c2bc81ab0d5e013c16d8173034e051a0d5c6cd043a05cc151875b030e03fc3a6845e835326dc0d4816504e906a61c489b7051a082c171817305f6218436141a7843617a2059c0370bf5025615189b500f205cc0b7803701ca09f201ec62f012a18d412781f680731abc0d381a9049e128c0478a31016602d406087eb0942124c43f87e705ce1dac44c870310ee)) (q (ReplayFast.packedGroup 6 0x1ce137844f089605740608131027e2af4114820d040608642078760807b00544de89b700321584357832d0b3e17343f5815112fa13c4005803d000a0e8403f89b50b3610f422980ab00e6036c07bc92112461324396871f11a60abc0e740db8d5e1734169815d018204c43178015137a26dc03f87430c2a25f403980d98ce61dfc32181ff11e102ae0d3804394860a1c4dc403d936a00544de89b7003201fc4be86af09e21fac2e6856102a2002c169832d0b3e010c0ae877f0c2a1abc1d080c1030604c44f5813f07b22404478892112460fa401e80558712073c46984c8808718bc00a89bd136e01fc2e682d30e86185435783a1000a02fc02a89b900e6020c06081830262181c4f5813f02ea0f641eb81b7011e010c22980ab016b1dcc1a140838b9a147411a847302be147203fc5cd08e615fc05a864480e718543178743002a26f44db86af0b9a01544dc82d3074200141b0815d018204c4303813f02ea06dc2ad833b01561ef202ac62f05a60e8400281fd034e012e1b0815d10fe181c0ba855b06761eda021c9b9011e15fc04e8039894e0a14521845b03e6012c02a807301b216aa00cc97d0fd600640ab85cb0b9a0b4c14689bd074226dc0028015017e12a4021857f00fe010c2e585cd05a616fc4de801512fa02fc01c80c10d6e04c409f88c9074200144db857f150e1fac0ab828d07b20f5c13f844f08a626d405389b901061b6429c884d02660cf41968abd01b6014c1424039937a0e840028015136e010c2bf8a8712fa1fac0ab85cb0b9a0b4c2df80bf0a3a1f9c3c08aa70a7226d436c8a45007221da03fc0f305aa1d6c3c085a70a3a119431c81310c2217c409f88c907b20f5c13f844f136a181c23f803d008b2afc13b8387037a08643a681ad0e2e093c320807f0ce614f4278892102ea11f400588d3008a051206dc75b136e0e7c16f82770521029e3b587fd0271020e3f58801007221dc05587ad029612f201cc28d11121ed401c84bc808725f43f581570b961734169828d137a0e840c1851d0fce1e040d18aa70a7226e44da862f0db2077c312813508a6052c25e87b510ed00663f5828d137a0e844db80150032206c021857f030610c4041881f065a04d40a640438032206c0218389103e0cb42e585cd05a60a344de83a1000a029c0c181e30a3a2a9c4dc89b507e2036c0be40a7937a005405f803d02de071c17183cb014e0a8c57d4043851a26f44db81ba807b26dc16f8053008500666b783890b96173416987eb0b7e0a344de83a1136e00544be80bf0242356c6b783890b96173416985bf16821fac4de801512fa02fc0c2878103462a9c41689b9003226f400a89b7059215fc4da85cb0b9a0b4c3f580f7026a05f200ccb5503a211bc0d28111045e006461083a1178a067c60e8927000a066c5ec803d0915048628e8465030617c42bf88c502421d6c4138131065a04fc1fb83d9157a1184139847e824326dc0c1857f1ab61fac1d08005105a0fc44db828d074204840ddc09d0239048646289b7030615fc1c48b5503a211bc0d28111168208bc00c8c2102de290c0e389b517b2087c09086330262184460e87170c8219cc493872d0e3e248401e8951055d020e21780db07ad00f666e8b5503a211bc0d280c9022208bc00c8c210c4627dc2d38d31137236c41468d45136a2f14628857b13ae01c46f188ed048225e44f686591aa221446b383ab0f56020c5aa81110af6314403885a71a6236c467989b71a8a036c0b781c70206042c08484fb133a04ec38d861b0ce2238469c898f035e1a3442088031b6a373401e408387b2101c4da89b70106014c0b780ed02fb052c2644083820618b416f404382de02741db40399372093c04780a303760cd403284a704bd005602189b902fa173416986af136a00e430a8015027e058429a40398b9a05f416989b50d5e185400a813f0f4214d200ac015001a2744041803880872a740068013050a02fc301878e807b36c46da82830b8206e401e8a168077010c01d8062847708ec3714213871609820fec4730afe060c0b08170816b030422e80b4839707f44df41af9a620e2c0d741b7811e072a0b3c4af000a0eb425a415f830a066a055c9b50b961f9c2df8b41055211bc0d280c902222d5411780191842188c0ee8c271866057c62889d70a46092c4de8003043e084c4338ae117b215ec2518bc509f6339c0b3864f1826132443087df1bc635bc25384a50d620ab46d88cdd19e61c6c30d89ef0b9e34ec6a9866310a20ab41bd8db10e5a1c7c31787431a8a1bc42a98d4d1ace358c1d588410f5636d43388dcd050617040dc8a17036e16f40ac88ad033202ac46f892101ea03ca125c5bf0946129c35884731372077404787430496274405f85cb136a132412787e70c1e122c01581650bf61a4c0a3892501a20a8a125c4a708e626e437541e983d21662122c2d3137d0906679824083fb0eb40fe424190ce33fc280423f886a118a11bc12913ad08d63c083a6843f2d54088844c84370aa42ea421798a2275a109c1dd18a21712108c77b0ed20e9a105c4bf0669081e4db829d05f107f64df84e10b6907e66ac83451ab507b64db8cf311c2094a0f5c9bf0d6e27ea0f4ca5b042107961cd852f07b9073e3bf883f1065071e02989b6837b18ec3b041bb851614fc19941af8cee35920d5c61702a6) (ReplayFast.packedGroup 6 0xa56597865c831f063c4934293939e249a148c9d31a7509ee13d89be851f253c4bb894c82b3370c1bd866f121a35140ac4289937e162453e858682c7058c361423f847e26fa03cc84500f206ba141c0cd0b01083e1078c2685032f142c18a8484fb2f1454284fa84f71194037423d82d6304c0d28bc502fa04a460d827b150902de0b8881d0c1e051a046c08d047a0d2c05b426598262f140be8c1b04ca2df20e8c87103a109ee60983d5144906e66d88de303722dd213cc3f5144e0fca0b0c7e702c1000600086b308c509de23b89be80d7304c4cf802510e22e244cb806b099509d600f8166842305ac108419f96aa04440cf426f978a05f20accddb1a9a08d4422846d1b6a05620dccdb1037105660ac826e83732a5414185c1042606e450b42738426285a138c55f072109be1348212837306e457f426d8192189a0ddc1bb0c450986064862284bf13b431142579c1a1392128ce0d07b5092e70784e4846b383c1f142139c1e0f6a105c2bf137d07d610989b8829700040a5419f833e063e0be818e83a3033455240959ab20d346ad4067911221da011c7d71299006e62889b502f62f141028aed037a2e3c4eb8bd90192188c291821b045a2cb41288d3112f2006c6a280950af6304c2df8b410046309c00c8e0f1bc62d54117811119ce2ca46d88d6f19ba28042f78d391662354c54b8d4d0cc622141d582350f56132c2ac81ef111a082c6da4023849626d4047801b03ba07d4015803102f62f646288bc5040a2bb40de8b8f13ae025410d822d04a234c406486230a462cb44bc8d450b7e008c5c4822f19ce2ca450480191bc636c46a886631ade21447078a011a72019c11a4023811e07740fa8023054603a4071831703a109462df8c51136a05ec5e2820515da06f45c789d717b2086c116825119e616dc5aa8de31ade383c2a98d450192188c2918b2d1b6215ec5a0822f0222339c38d8b8719f6196459888511aa2359c1d587ab0ab236d44208d631a9a34ec12b89b502f62f141028aed17b2086c116801b04a208bc38d8d450aa635bc6d88e0f18a206f45c789d70192188c2918b2d19e616dc6738b870cb221446f18cfb166235446b383ab0f5615646da88411ac6353469d824b006200ac04781dd1466019c0748109064e038a12bcc271826160c2dc888d00cd092e6d889b90aa635146978c51136a05ec5e2820515da06f45c789d717b20324311852311da25e432c8cf3043608b42db85e11aa2359c442824b04a3006c04a80188497383c6b78de3059e08de2df822e845b15ec4e7824a812b35bc6f182371a6231445e28205136a05ec57681bd0af62f6410d89cf124e275c06486230a46092c5968979012a383c6e189b719e616dc6a2837b1b62095c6838d09045a1f4466e8aa519ca196467d88511666094212bc37b1b6228246a8866310a219bc26388ba84a319bc6a887af098d092e2bd8c51145108de5e28205136a05ec57681bd0af62f642df8b410436273c49380c90c4631444eb8523012a383c1bd8dc31b6235bc6f18b55045e04440388b2d19ce2ca45c38ce719e61c6c67d8d451662154c6a8865d0b5906be0d78840812b02542df422f936a15ec6288bc501a502565e28205136a05ec57681bd0af62f6410d89cf124e03243118c5113ae148c00d80310056132460980d316de339c5968b29170e0254068c9b7049e075c1d0808f0d2615f451b80b3021e04341b882290896007c03083fb024a034204acce706f6370c6d889b91a5e2e4c679871b0cde33ec5988d391a8a354c6b7837b1b8636c44dc8d2f0aa634e46b38d4d0756358c3d58094803f137426b89c8803726d44df84c9084a2a840158031049e26d4395817b03ae31445e2820515da06f4609812913ae036c60d857b17b2086c5b78b2d01a6339c5948b871b6208dc679822f19f6023c5988a3719ba35bc00d8d31064e0cac6ac865d10a233cc1cc8d451aa2359c1d5801f1101006e4da872b045e00c40158d6f049e05ec0eb86930216267466e8c5118262f141028aed183615ec5ec821b16de06f409489d701a6339c5948db101b62cb45c38e0d02ee006c120c46b0b95006e6f1801a846f31444da8c1302f62f141028aed183615ec5ec872b04362dbc069871a803f378c00f42359b6206bc1c588411ad236d42f3422f98a226d4609817b178a08145768c1b0af62f64395821b16de034c67381bd0252275c59480db165a2e1c6f18e0d137234bc6d88b931a5e26e46a28d6f0aa60b3a114c8e50531084e0478334810f26d436c81750ab6021a0d7c213035d087e26b8166842305f45c141f5844a07d200dc5ef13fa2ccc69c801a839f2f640e7401b9b86006a0bec17d13aa251c45e821a8417210455d8d6283ff2f140af41e9978a06da0f1c9190a6d074627081dd02cd057e0af89d5128e22f433f41cf81562f844a38aed178e19fa06dc4ed01b506760ce8c1e838f067461040c9833a03220d2c1a5183d06f60d28c2083770694064419f833e17720dbc19f0bc5063e0cf8c1c82fb0aa40c7416b855211ba0afc1d1031d0536108817082970304098414595c626fa09cc95b041504ce3ea816a82431e843f4898481b7188c11b88ea81570744237408783d226d201ec1dd090d004e0098086803300544de8019136e01fc01e8019136e26f405f85cb0b9a0b4c27086af000a)))) (q (q (ReplayFast.packedGroup 6 0x1fac00c808f009201dc35780571302000c0028473059228e4161857f050a1ecc00985bf0102169c03484730b7e004c35787eb011e1764078823b01c101a605682a302e603fc0c3874d04ba087c035806d00d20bdc12681b480d702bc42c821d0eb620ac22f857902c500164db8005013a1baa002c019136e0014001806b075a291431780bf00f2066c049801280f3006400283ad033600644db80bf07121fac03b898103c20c2c00985a701e220a441780e70b7e02fc1bf808f01d20dc42ec814b00da0bdc03c40e9830e16fc05f833901c20724228824f04e1039e0b28172815f1fac4c08142815b1b3419b82310362087203cc24304e901ae00c8207003226dc03b805714e60a8c35787b301fe018c2df874d0c5e1c5c03c824f1486024c035817280f30014245406b80da0b8a033c2a302e600dc071401f829228741fd4019936a26dc0248bd90e861abc0e9839516820ac41088b8f04c231444eb8523003e00641bd8dc31a8a36c4613857b19e623b45aa81271ade08b42db8cdd00ce1b5c4dc8d31003a17845578ba116fe353442883ab0cde0a5c5e2822f00d601e2033c0191b86007c1bd8db103a61abc6b78bd90e860e545a082b104222e3c1308c5113ae148c4768cf31a8a049c11685b70aa62e44428866f02222d5466e86d7045e2f240868b570d820be200fc9b501d226e415689810fd6023c00c86af0e8618bc2df82fb0e2e08ec2e6871f017e1474453894d00ce012435787eb114e0a3c05f83ad011e216443082af032624440d1876d0eb6209c3dc84270abe15b430b869301ce0dc400f83f280cf019c07080ad1372023c2df82ad0fd6019c05f81410d5e14742e5862f0e8604fc45387eb00920ab44c089190f4229644d2814d0a7a05d2056c0af094e02b4151801d136d019e033845481d30ab407488a70a3903a6357895b1302008a045c0e90212089c18b8541011501264db8049137213841d6801d0d5e077411d8019017e280c1048203041a1f642c84049982635bc4db8c51136a2f14001820517b20694576857b0252036c4eb8cdd0b7e2c8c5a0821b045a2c845aa80d3009204445e082950aa633cc00c85cb0b9a370c357826b1b620dec08688510cde35145ab86c11a9a0bd4177414b88e62982099c13302e217e40a54139936a15ec5ec8bc50b7e2d545a08119822201c208ac99f1756160a086cc1318a233744cf823b004a21c45d58281007a309a00fc10d003d02b616680ad027103763f589be810b102c070401d803a011e4da84c9011e093c3b2401d822a03bc4de80770e862f643578a85003a046431e80ed017e0e5438b85cd0b96093c16984f9011e08446e1801b080e04ec0bf808507b206044e88c13008e03746b78d4506560c946988d5905f9046608a811903e2065208cc11501de26f4357819507e20b241618a3903b6309c11d888d00ee2f641368cdd18a227d4609819d15aa275c5918d6f1b86023c08a80ef149a048c6e983f91a8a0b446798aa10b7e341c4828db116aa08bc5a08111136a2f141738bc90502271c5c2811883e326043578115137a0014010c5cd05ca04ec0778021003a023c11d82290896113c20385bf024607c405f83fb046608e416e85850d490b9627c87f9051108ee12782fe823304641728851153504560e986af0b9a023c4c087430e2e093c3b28a4d02460c04067c115086a183c2b7813f03e2033c11d430180320852091c125024607c203bc07713790856252849907f501de357808f042a26d400c8149075a01dc526830107f5085635785cb0b9a11ac3f58dc313021abc6b78c1316aa02ac0d281110b7e2d040ff8129037622345428021003a062c14485891b6203bc4ce813b136a2f1436280031a8a0ebc0cf8cdd042a34c451289f7184e2c8c0db897b0a9a2e84428866f04ae285c12882a5121a0eac1418048860312643b2406d80d201b434942e782be2f642bd82e685ff1ffc4da40e7821e0dbc07341cf982602ac0d281cf02522f644da8bc50af619fc4c542fd99ba314415a89f5038e0dec6d8812913ae2c8c53588510cde095c50b8251054a24341d586c10a9a2c745e2821a85f71cb43ff42d98e2e093c2fd41c5838a0b62058c90d01610b8650489c305c10be61d582f885df243417742f9921a0a946a6841501ad0b865c28b7f05c108d636083ab121a0a941098a17046a2e02176c50514b902c611a8567016109ce34082ec816302c413942cb8a9a1b5c36089c30756353416542f5942a2552176c24b06f60bb2179c759059f0dec16742e190a20eac154c66f121a0aa214bc9dd05c1035e14b80d685df2114170c2a505c10bb61528272828714f40a142838d820a0c0f142e987f62814529408b811611d4071824f06a10b9e33f8b1c80c3046c03042e583c6267c1d58b57121a3534152807905c3159c14b8dd701ad0b6e67886d685b307040b942d7854a0dea167cd4d15260eac165c525108a2b644ee82a8857f0eac15ec90d0549098615882608577067413042b5838e0982158c26f038d0a460ff81c684d304d414241e38d822dfc2a9826882330a445bf8d4d0231045e08b81e2852b154c14a42a9854a08d413942699a62270a058cdd704d100064df80b1000109a66ee8268846b376c11a42a59bb61a1a023c047007d0a7e6738b288497378c12542579bc6095a14bcde309e9) (q (ReplayFast.packedGroup 6 0x26dc2398cdd184e04445a0826f16aa26f41d08d31002e35bc5e282650d521b5c0e68b7f075600ec0da80bb17b20d642d381650546039410c855f035a35140ad8481138900ee6b78cf3036a01b40d74017936a005c1278974802f26dc6288bc5040a304c0d281bb19ba27d44de8db11ade00ec2828cf300ea34c403b89d7120a2c8c06a809316aa005c088815f184e15445a38bdf16fe21441d585bf168206dc13286d7036a0adc4cf890b03de22346a289c480db309c13e806c802f03546798cdd0102024c4cf80bf0b7e072c00b8d6f01aa01d44dc8d3119e633746288bc5007601dc4eb8905010228245bf83ab1b6226f41028c13034a06ec4fa8b230cc221446a28d4d15f614144f2824d013a35646ad81f9012a1ad429f8a4f038a0bdc23340d580ea34c46798cdd178a314460985bf168202fc0be83af1766073436b8b11184e270c0e58afb002e2e22040cafb00ea26e44de803b0a0a0934040409381aa309c03a8d6f1a6206bc6288bc5040a304c0d281bb19ba27d403b89d7164633cc4828db116aa057c2a88b4717be024a06ac0751a6226e467989bd007614141268afb010235bc0d78cdd18a22f1403b89d7120a081460981a5037627d46d8825314121984049cb7f10a202361d581b480ef304c10281a5025205f203accf319ba31444da89bd0006304c01d8b5502fe1b5c0e78b21178a081457681a503022f642a98505049a36c46b785bf045e2f2414a885100ea2bec4d383ab036a01dc5d38b571a5e267c040c025171207c41518097011901de6b78bd480eb26d44de800316aa073c66e8c51182605fc5908bd9178a19fc1028aed034a0604679806e80db3374609899f17560a02035cc130e0e2334269403b937a33746098bc5040a06944da8c51012600ec0018bd915da33cc0c0812913ae2d54482867f00dd00ee4de83a1009200ec1f783e7012601ac03b806d18262f1410281a518a2090c4dc807508a615dc5aa837f02be04a4040830b061226f41d089b5110e157425d8183026a0f642b0828d0fce1ee2040c9d71b6235bc6988c51178a081460981a5037633744fa8b23137a0e846a289b9048601ac03b806d009200ec1f380750aee07e4535885116aa0934225811f168209942a689bd074201b44dc830b061234c4024803b07de01ac03b8d45048635bc2bb837f03f21b041d584bb19ba26f46b7814f0396020203ac30b07420f7403a83a108920f7400d826881032e9c033c9bb036900ee0498c27048609344de83a100d601dc427837b00da31445e28205182606940dd8cdd13ea36c46b78dc30076024c6a28c51178a081460981a5137a26d4164806701e226e469881f9050a053c5ec8aed0252275c6b78c51178a081460981a5037633744fa8b2314d6069c0fd4067937a0b0c16480930742090c126857703ca04d404080f1137100ee01d85bf01aa2d045aa86a916d2067c0c7826515f22cb4590866110a219bc08c89b90b0a0c74225840107bd00ee6e18093184e090c12689bd074201ac03b884f06f601b46288bc5040a304c0d281bb19ba27d46d88d6f0b7e2d045aa86a9033e04440c7826515f22cb4590866110a219bc08c89b9040626d431789bd07422914127806d00ee01ac05f89e5021e038c2c6813f06fe36c46b78bc50b7e2d046098205034a04445aa818f0d52067c57c8c51037633744fa8265165a090c126884f164219844288093184e06dc6a289b91a620c240fc8bc30d820eac0568ba70396242c0a78057007622340408a7300cd080e184857703ca112409a801b010104665a08c5116aa099466e89bd178a26d460980030aa62f64679857b023103c64da80f080ef141426e807682db304c0f4826502d907ee6d8885119ba130405d41a398262f1462881a282ff05fc4da40e38abe157407141b59b622bdc57f800585ae0012037cc130af635146d88d6f0aa62f141028adb163a2e444288d4500de2d5408a406f8af635bc2a985bf084a034c2e685cb179201bc0da411599ba1b5c6a28c130af6309c6b78553022216fc5a080d317921b041d5809d022a3532078c9bd06f6370c2bd8c271ade154c4db8cf3000635145ec80f102c716fc5a040f19826067466e826f0252049c5ee8c13057633740ce826f025227dc3268db101e22f1208cc6d716aa35146b78c5103962f2436083ab02c62f5408ac11516ad03c66098cdd16aa046408886d701e21c1c5e48bab0a1503ae0758a590e22093c0fd41f19016203c2b18bd683d7154c4b041cb97b208ba0e4c14b13860094438803c81d303a41bd41b98756091c05d41b58d8206c61d580bb9b62370c1bd80ba834f2f140be81a384362eca0cdc1ef081902de3a180b683270e5405f806482332d5408c40bb8cde02ea057c66f015d02ee15e8004815f0afc00240678176019a002c005015e095a0c8c25b05d9006600c81ea830304a406d8b4e82ff2f141734005942e0944002821282e30014009401d803a26fa0b1c005016105664c089be829b0014139414b800a0b3a0a1c00505e503c6002823481d3001416540e7800a0b82057c005049502b60028158813b00140dc4093800a09da040c005041501e600281ca80ef00140a2406d800a12aa035c005032101a621389be809300142da4019915a26fa009c397137d00164de89b7003200144dc81a6800b00640a789b5136e) (ReplayFast.packedGroup 6 0x304c5e28205034a2d540af812918a2275c2a680250756007a012c1e303a21b0200fccdd0dae01844de8051005a34c42df81dd0396007c4e1802510e211844db8a0303220ada00fcc13178a08140d281bb19ba2d540af812913ee26f40288a9d18a2275c591802d1a6215345ef8d4503ba26d46b784e1075a059c03c81530612141427f8a43136e2ac400f801700bd007e6e1801f037e052a030c05119ba00b46988ba70dae304c5e28205034a06ec5aa815f025227dc62889d7164615345ef8d6f048e26d42e5801719ba0184438899f035e17340028dc313d629da030cd45011e077400b89b5123218bc0308d591ab61ad4552884d044a03aa030cd6f19ba005c0a18dc300bf04844f5851c805b26f4028808f03ba172c00b89b5123218bc4db8191005a1f9c2fc8acd017e13841d6816700f20c7c04584ff0e86115c5fb823b03260214174402d936a26f44db8017123221fc3bb85430fa6172c43b80bf07120fdc0168519136a005c53b85f90fa621fc43b88911126246431781330e0a2354409867d0cf211e408b402d83ba13841d6816700f200b4030405196aa08ac4dc8051136a15ec5e2815f182626f44db800317b219fc100405198262f1410281a5037633745aa815f025227dc4da89b9137a26dc00181cf164633cc00b85531a5e172c36b8bc317de35140e189b5137226f44db800310fe1f4c2a98d2f002e24643178cdd1ade050c0a581c91386093c08388971336072a002c9dd0d02001201ec04918a2370c679803c8093172c2e6801714ee27ac4da403d9ade304c2df8b4102d60694137812913ae33745aa811104ca15345bf83ab037627dc591803d17be14946138bc5036e26e4074814d1ab2356c4ee8349108e1a8c0d7403d99ba26f460989b719e600f44da8bc5000608140d281bb15da04a44fb825318a2275c4828a0903d601244da89b7137a000c5e2820515da2f640d140499b8633cc2a98cdd1ade3514074403d802e15845fb89b4807733cc4e3401b968e2e8200bc9b50b7e2d040b58c13034a06ec4de803519ba006c69789b9002e36c46b78553136e33cc00186d717b208442bd812913ee049c2b48a25164615345f78bf110a20eac0da8bd5138621c4012803d03a900d65aa811118a209940b1401b811e00d400d89b6806b005c0ef8790803700d44de803b003600341d08abe806b00d44de800317b208dc6d88d6f1a8a00d46798c51137a000c6098b5502fe2f640ce82110302154c66e81cf120a2e444288bc50cfe1b5c27f85051ade00d466e84d317e20eac67989bd00062f64628808f002e01bc0da81dd15f61224159403b850a26f41248c5119ba304c01a89bd00062f6415d89f5033a2d540ff812913ae2c8c04780171b6235bc0f08aad017212143b28bc502fe2e24590866110a233cc08a40358b7e2d040b5826f037a06ec609812902222d544de808f002e00ec0fb8bc50d52067c57c8523006a059c6288cdd041e099459181b71b6235bc6988cdd0a9a2f7c4288017011e07dc4de8167041e0ae40b884ff0a0a337462887651a6235bc4db8cf30ac61b5c0e68b7f075606d46a281af0336271201ac017011e00ec3b28791050a02cc35a8d6f1a8a00d46a688451b6216fc5a0816b04de06f40dd8c1302522f14354819f15f2148c66e8b231a6229ac428811116aa3144132854d0d82023201acc510b7e023c185801719ba1e4414280b3137a006c5e281f3027e1d940fb811116aa2d0405f83a11a62304c1328ba70092141427f81cb00a200d41158c27010100d648581b7184e088c244820d02aa11ec145810f006a15dc1ef404984ca2e9c5e28c130092083c0db816d121633c40f78557132e15fc0c6843f010d00ee2df8b4102d609bc0de81bb182604a40888b55137a0e84698808f002e36c46b781dd03be085c6288c2711d62f14132803b165a127c1428d45016633742a68bdf10a2017c6a2849f03ba309c0888c13036e314435889bd074234c404780171b6235bc0c5888d027629340d0890b07b22e2c5d38319050635641d580ad131213c202fc6b50d820eac02f8ba702da072c0d48cf080bf35bc033403b98a216fc5a0816b04de06f40dd8c130252085c4758cdd1646077461386b102222d54698808f002e36c46b78743178a09940db854d17be214401d888d0342242c0a38ba70c2a2dfc0d8403b9b6235bc62885bf168205ac13781bd0376304c094821711d633745918d3102222d544de80bf0c5e07743a182650a9a2f7c4288b210076309c358808f002e01d40fa809310e202cc08582d900be274404a83590b4e040c2ec8d451032356c36083ab036a21146a6816d19e201da04accdd137a34c46d88d6f1b860dec08e82db01cd024e6d88d6f18a216fc5a0816b04de06f40dd8c130252085c4758cdd164634c40888b5504ca15345ef88510d6a351436083ab03ba309c6288d6f036a21146a6808199e605b203bca390dd501d66d88d6f18a216fc5a0816b04de06f40dd8c130252085c4758cdd164634c40888b5504ca15345ef885103ba309c5e281b7017e023c00b828b050e0a8c4e880e5006e1ad44cb890b174e2dfc1d5809d12a900ee62885bf02d609bc0de81bb182604a410b88eb19ba2c8c0ee8c270aa21ac42e585cd017e34c404780171b6235bc3d087e719e624145a38bdf10a21d0c05b81a119e6))) (q (q (ReplayFast.packedGroup 6 0x33ec0de812913ae2ca438d8b311a5e34e46a980db165a2e1c4dc8db117263834018802f006610b421c8de300aa0d6c4df8b9e80ab370c1bd866f1a8a131c4ed4043808626e2027c38307ed012e063804e808b023c045404386d207d201dc77710fe1f0200fc01f137900561cc8096801700544de803b136e01fc005403980ce16c2005c00b007626dc4de80bf0b96173416984e10d5e1424039400b802a26f44db803b0ac21abc196859f0b9a1fac0a8897d09e2002c01c8509074201fc4da859b087a114c021804b01ee1abc2e682d302ba0304098862f002a26f44db807f0e8618544be804b01b1010e0438042807326d400a89bd136e00ec03f897d0d5e13c43f585cd0ac2054400582d3065a167c01c815d0efe185435783a10182060c09889eb027e0f6448088f11242248c1f4809b00a900e63178015137a26dc03f85cd05a61d0c30a86af0742142405f80451372012c04180c1030604c430389eb027e05d41ec83d7011e00e4229886b0169012e30a862f0e8626f435785cd05a60e84284836102ba181c0ba855b067621ac3de40458c5e0b4c1d0850903fa021c02540399372023c2bf830d007100ee4be87eb10ca055c2e585cd05a60a344de83a1136e142400a80bf095202742bf8045013a172c2e689bd002a14244db87eb014e26e401d404581e60b543ad87810b4e14742328639026218442f8813f11920f641eb827f089e26d4303847f0136011204ec5cb0b9a0b4c4de89b70a12060c28e8781154e26e434f409b936e0b7c029816f061a0eda04cc1dd0969016602c82e2812f0a6c2028a04807700ec559409386d6024a04ac9bd058a0fc200fc399003d022e1b4856c810f00b44da4081811626fa03bcdb100ed01f6521848a80f305cc2418080804b009403c405f92321a9a016c02d0589015e2278503049a065a016c39900fa26fc05f808710aa256c4c0838300ae00b402f875b0536219441485a701fa097404d408780fa1f5c4df407d8a1210240168865074205ec28488ff017a1bc40438a4313a201f42d388b50eb6017a016c02d058901e60b781db025500b61cc8097012a26fc04c897d04b2015c1c180c3005a056c03c40998132025c0a9825900ae140c28380bd07060f2c13180c3021e1b1426d802d0b4607040d94099812e0e6443f809504cd025e1c18095137e26043eb805705be1d6c357858712b6030c47380ef017a041403cc05705d629b403c408182920fea03cc7d3017a21ac432803d106622d415385a7031601e2016c17b02f205bc0168080812b0b1428483a1012a23fc1f840958742142416283f10b36170c0bc844f089602f41c18a1100ae0d9c02f813d02de078425a84d709ba168a049c3670a5d021e1608086811b354c6b3408b87361f22043c30d0dd1021607a842880d301a44de4081813203ea03cc2a300c501de3d5854a80eb265c0c685f4800f0164003406f84aa044c02d406d937e243a009c9bf0a120c14009406b88c207da034c2c50811019e41d812f105d018617889b680bf26dc02b838305bd016e04b810080a31b6439b404f80a6040a024c4e3070900f643f803c80831f44171403d8ef20d0a01dc2c7058205ba012c3a3004900d62888040805b031c062816e804b0e940b7401f937a111450f8442803b260c4be829d07f9006e15584b48033049405083f8802f26f448f839908850026183830302dd001e4d8805a800b15ac003400389e60022000c00100d2000400185cb0b9a00b400c816100bd000e628800317b2304c15d819d178a08144da857b15b604a410d84590a4604e459685bf01a60a7c01d8bc1170a00145f88001936a00040018bd916aa07fc15a82910af62f1433f8293039e148c08885bf168201c4596801f009234c467985bb17be072c00b80048003007c00040179a622dfc58840059ade06e2001c04f0b9a005c2e580510b7e26f46b78d45136a33744db80031a620014679837b18262d5405581a5168209bc0948dc3022236c412c8c2718a215444eb8181120a006a002c743136e26d44de8003137200146988cf318262d5405581a504be33742df826f025227dc2e680170b9601446b780bf009e351400e8389004a173400b85cb00a2019c01e801f0b4e06ac414875b077209e428e8221071e00d2012c2190216042435a8b8903da29ac5e281b90d5208f433d401d936a26f400189b9000a015c2e680170b96014405f839900ce03ec05280ff0b4e042c15181ab0195006e1328b4700361b5c4288025015d000600b80010b9617340304005800a0072034c00501f1019e002815880c3001411f4001800a000202fc00504f50066002801880a30014235404f800a2a82024c005009d00f600288e6806b0014034402d800a091200fc00501b9005e212800598a226d46098bc5040a069400f8b5502be04a42bd85bf0d52116466e8cf3120a06ec4fb8b2302222d0413286d7184e01ac5c289b70b9626f400b8d6f005a000c5fb8bd91b8601b413e8b5716fe0eac2928bd5000900b600f8d31005a34c46b789b5003e2f142df86a9184e33746098205034a2d540af81290af61164679890502222d0413286d700d607340dd89f716462e146a2803d009221c40668dc3154a050a016cbc516aa057c2df86a919e6337461381cd182623346a2803c803f00d46798cdd0dae00b46988d6f1a8a) (ReplayFast.packedGroup 6 0xe8425589b916160d4c1ab830f095a26345ec87091a8a34bc1178b41022209945888d4d0aa6304c5e2819f040a06940af8b8f03d22c7c5e186c105ea036c5968a6b0a4a001c1ae885f0a4a26e4585876b136a26344dc8005131a0fbc56e848c800b00fc09b89190db2225c25e8675000a00e2003c9b50af635144dc8111137e304c5a086b1178a185c36a86150c121b4441788291b8630f4153875b06f619bc2c18187097628bc5318019080a02c40038db0801302fc00186b100122bec1d08509136e00441c1800d002a002c040400d88c20a8c00f83cb00a6138400d400980061092003c9b502e60a8c0c4803101bd000e66e8003131a21a4435885f017e2f1410289b51a8a001c6138981130e012c4df8509075a31446098009096616fc4fa8b55034a26e4697835d06a60c341878b41022209940f485530c5e067c0c78b1f1646153453586c1001a16fc4df80bf0216037c01b89d102890036006891900be00ec28f800f0ffe08ec3a1871f0e5a00cc15380f502d21f32006c111130226fc6288265131a14244c483ad09660c341ae80091372304c6e18bc5136a36c401a837b110a2744337800d002e007461d85b900ea079c241803d07b100764dc8553022234bc4df8c5119ba242c5d382f51a9a02c453189b700aa2f642bd84ca800f16fc2e58003131a02fc4da80570b9a0e64010801d00420e642df8003131a02fc28481dd013226241a983571466001c1518015136d001e187830d01be0f2c01382ab004a00ac00f805d08c20054003401d937e11ac02480230c5e26dc00a811b070605cc1e5808900b601bc029874d0e2e093c020806b012600740ed40238212102c17489b6804300444db401f83b2027a004c3050de1000e43489b5004626fc2c38589051203bc01085cb0b9a0b4c022802d06c60d6c1af850706aa16fc02b886b10be02fc4da89b90086023c017828b0672002400f801708961ee42af80df021604243b0800300f1011601080bf008a00844da802d805a26da022c04702f205ec022404780d226da004c1790c7a05ec216800911ca093c15185eb00c603fc054804d045100261b4808f014600240328229005e114c028404593720da400489b7058a0d92010c021136d00be146880903e9008608885bf004602fc0178369011e008411d8064804302fc01189bf10d20a242df8589136a03bc435885f06d20b1411d8021014601140b982990536114c027847e805f21a414485cb0b1226fc2e682d306f62f145aa89b50af62f6462885bf168201c41028aed038e2e3c4eb822f053e33745c584d31b860ad44fa8b231b6226e46978295174e00bc442866f04ae285c12882a5121a25542a98a14804721a4435885f10ca26d428489b7058a28341c189b9005a008c4db8a0d07060b1443488650e8626d44db89b9005a066431787170e3e1cb40234023875a29146e189b90aa633745e285bf0d522d045aa820518260694088818f033e2be46288265164234bc67986d716662f641178ba7005e06ec4fa8b2d052a17342e58d451a9a2854292805906f619bc0868a6313ba0a9406b8dd70ace008c6d84059807e26d431789b9136e16fc05f805f0eee00ec28f855f0dde00e40c58897049e1c0c0eb86e700f6016201fcdb1007d008e4ad8022808f185456e8673091a24840234055941a021c4dc4019875a04b400c845a80a3023c0a087b880730a9c01c8174809f01843dd40478eb6021201ac98d13020512019c0330f6211c2010c047009e03bc4de805101da17342e582d309f20084006840702760f74217803480a3013c02880210329014602780ef012900864c086af009e26f42848020809f074c35785cd011e26043a18717049e1d945268123019e002c10a404b8376304c0d2404181120424070403f9b860dec154403580122a2a019c0910bae0502018c55f00a100be2a9808c805700d401f402389f2008a008c0bd009d003e03e89bc801b01542848055001a00cc4db8ab2801b35144da817b178a08145768bd9043608b40068db1037a2e3c064862318a2275c2918055137234bc2a98cf311da25e432c85b70bc235446b38885001e01540088055001a002a008c0110a11003e61385bf0016383c2848de3168226d460989b71b6215ec6288bc516aa08bc088871b1a7235346b186310f5615646da88530d1a160c0f7888d1436003a008c05500cd003e38d8d3919e6378c6d88d4d1ac618c43d584c51139003602a83a1136a00c4015804b001a26e4284806d0f89003602a85090b7e01cc006800f006600ac0188055009626dc017801110d60e8452287d30e8621fc1c184bb14e61d6c03b804103160a8c06f83530b5e1bc4358878480830a9c4da855b00821eea03bc42910c901ce02a804b00cf0e8421d404b8b7e26d402a83a1006200bc01580330022003c00687eb0992260406889b910d626dc4328383097629cc3ad82a11052169c02582a30316239426782a708a600f202ac9b5137e13242128aa1005600c44da8055011e28dc1b4405582ee090402a8c51136a304c0bd8bc5040a2bb460d857b17b21cac10d8b6f01a6339c6798cfb037a04a44eb8b290e362cc46978d391aa6036c5968b87137236c45c98e0d1a8a154c6a68d671ac618c46f1807680ab31444da8c1302f62f141028aed183615ec5ec872b04362dbc0698ce719e6)) (q (ReplayFast.packedGroup 1 0x161a002c9bd1729000e4de80030d5e26fc0028055136d001605f886510d2000c0048c270b7e1c1438686af16aa314435880130b9a20740c289bf0a12) (ReplayFast.packedGroup 0 0x3c00713721342003c4c3137e260435787d709aa))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 20, ReplayFast.get4 done.1 0, ReplayFast.get4 done.1 1, ReplayFast.get4 done.1 2, ReplayFast.get4 done.1 3, ReplayFast.get4 done.1 926, ReplayFast.get4 done.1 740] = [0x4000400088060000880800004000000000000a00040100004201000a0000000, 0x4000400088060000890800048000000001040a00440100004201000a0000000, 0x4000400088060000890800048000000001040a00840100004201000a0000000, 0x40000004000000000000000000000008080000000000000000000000000, 0x400000000800000088000000000000000200020000000000020000000000000, 0x40000000000000008a080000000000000000000000000000400100000000000, 0x8000000080000008800000000000000000000000000000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4000400088060000880800004000000000000a00040100004201000a0000000, 0x4000400088060000890800048000000001040a00440100004201000a0000000, 0x4000400088060000890800048000000001040a00840100004201000a0000000, 0x40000004000000000000000000000008080000000000000000000000000, 0x400000000800000088000000000000000200020000000000020000000000000, 0x40000000000000008a080000000000000000000000000000400100000000000, 0x8000000080000008800000000000000000000000000000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hg 20
  · exact hg 0
  · exact hg 1
  · exact hg 2
  · exact hg 3
  · exact hg 926
  · exact hg 740
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode0 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400088060000880800004000000000000a00040100004201000a0000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4000400088060000880800004000000000000a00040100004201000a0000000 (by simp)
  refine peel_all [29, 31, 44, 53, 58, 76, 86, 101, 103, 154, 175, 183, 187, 205, 206, 215, 219, 234, 250] 0x4000400088060000880800004000000000000a00040100004201000a0000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j16.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j18.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400088060000890800048000000001040a00440100004201000a0000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4000400088060000890800048000000001040a00440100004201000a0000000 (by simp)
  refine peel_all [29, 31, 44, 53, 58, 76, 86, 90, 101, 103, 110, 116, 155, 158, 175, 180, 183, 187, 205, 206, 215, 219, 234, 250] 0x4000400088060000890800048000000001040a00440100004201000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j16.mp hpred)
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
    exact (j23.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 55 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j22.mp hpred)
  · change Q7.OrbitH7.ext p d 58 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j21.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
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
    exact (j19.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j20.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400088060000890800048000000001040a00840100004201000a0000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4000400088060000890800048000000001040a00840100004201000a0000000 (by simp)
  refine peel_all [29, 31, 44, 53, 58, 76, 86, 91, 101, 103, 110, 116, 155, 158, 175, 180, 183, 187, 205, 206, 215, 219, 234, 250] 0x4000400088060000890800048000000001040a00840100004201000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j16.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j23.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 55 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j22.mp hpred)
  · change Q7.OrbitH7.ext p d 58 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j21.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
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
    exact (j19.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j20.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode3 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40000004000000000000000000000008080000000000000000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40000004000000000000000000000008080000000000000000000000000 (by simp)
  refine peel_all [103, 111, 206, 234] 0x40000004000000000000000000000008080000000000000000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 55 ≠ false
    have hv : Q7.OrbitH7.ext p d 55 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j22.mpr trivial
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode4 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400000000800000088000000000000000200020000000000020000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x400000000800000088000000000000000200020000000000020000000000000 (by simp)
  refine peel_all [53, 101, 117, 183, 187, 215, 250] 0x400000000800000088000000000000000200020000000000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 58 ≠ false
    have hv : Q7.OrbitH7.ext p d 58 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j21.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j11.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode5 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40000000000000008a080000000000000000000000000000400100000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40000000000000008a080000000000000000000000000000400100000000000 (by simp)
  refine peel_all [44, 58, 175, 181, 183, 187, 250] 0x40000000000000008a080000000000000000000000000000400100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j16.mp hpred)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j20.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j11.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode6 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000000080000008800000000000000000000000000000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8000000080000008800000000000000000000000000000000000000 (by simp)
  refine peel_all [155, 159, 187, 219] 0x8000000080000008800000000000000000000000000000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j19.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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

private theorem collectiveNode7 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1
  · exact collectiveNode2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 (by simp only [e0, iff_true, iff_false])

private theorem collectiveNode8 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 = (z 0).1
  · exact collectiveNode3 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode7 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 (by simp only [e0, iff_true, iff_false])

private theorem collectiveNode9 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 = (z 0).1
  · exact collectiveNode4 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode8 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 (by simp only [e0, iff_true, iff_false])

private theorem collectiveNode10 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveNode5 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode9 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 (by simp only [e0, iff_true, iff_false])

private theorem collectiveNode11 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveNode6 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode10 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 (by simp only [e0, iff_true, iff_false])

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveNode11 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode0 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 (by simp only [e0, iff_true, iff_false])
