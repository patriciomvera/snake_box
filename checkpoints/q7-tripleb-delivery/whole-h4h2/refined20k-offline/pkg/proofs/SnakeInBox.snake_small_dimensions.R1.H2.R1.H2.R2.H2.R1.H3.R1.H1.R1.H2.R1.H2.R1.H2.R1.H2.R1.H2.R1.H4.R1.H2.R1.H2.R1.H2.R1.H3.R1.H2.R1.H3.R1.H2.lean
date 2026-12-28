import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d239c54869)) (.fork (leaf 0x1d21e434865) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd4da2246)) (leaf 0x3542e8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2744a893) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10760740c)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1021e434839) (leaf 0x148860))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xeddd4254)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb5563234)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x10218428821) (leaf 0x11f637270)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023c4768e9)) (.fork (leaf 0x10a16f) (leaf 0x146685286))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe0dba372)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be33c4f88f)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x111e1c268)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x6a054)) (.fork (leaf 0x13623445883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfc5f13e0)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x11f88e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13d8ca)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 10 4 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 24 7 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 17 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 31 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 27 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfa1b43284d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xdbdb035e)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xbe15c27847)) (.fork (leaf 0x1422644b889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10ce12422)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1021fc3783f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xf55e3258)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x11d80a)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x126e46274)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf21d432855) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe6dc6250)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3cc5a8b3)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11762744c)) (leaf 0x3a43686b0d41a630849052)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19222424809)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1025fd260)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xcd593242)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13f84e)) (leaf 0x1ee39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 29 4 (by decide))⟩,(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1d61ec35863) (leaf 0x13de74282))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd85a9248)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x7e0ec1782b)) (.fork (leaf 0x13e2644b893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x10a60d264)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0xf61ac2d83b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf15db256)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb956b236)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12363f272)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e61d439863) (leaf 0x14968b288))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe3dc037e)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3945a8a5)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x114e2226a)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x168eca592))) (.fork (.fork (leaf 0xae15429813) (leaf 0xff5f725e)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2702e03c03906c0d014018) (leaf 0x120890)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x13365f27c)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 11 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 25 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 26, 20, 12, 60, 92] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de3ac7386f)) (.fork (leaf 0xe21bc2782f) (leaf 0x1438d6))) (.fork (.fork (leaf 0xca13422843) (leaf 0xdedb624c)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x20238440861)) (.fork (leaf 0x17627c4e89b) (leaf 0x2b3))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1348b8)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x5)) (.fork (leaf 0x18628c41803) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf95eb25a)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x11e88c)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13c848)) (leaf 0x1151dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xee1cc33837) (leaf 0x15069928c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe9dcc252)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xb155b2b4)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x11b62f26e)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x13a2540e815)) (.fork (leaf 0x1a228448889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xea15422815) (leaf 0x131832)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd159b244)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13866927e)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 13 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 35 0 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 16 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 0 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63b4758ab)) (.fork (leaf 0xf61b435863) (leaf 0x13be704de))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd65a5348)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xde19c17827)) (.fork (leaf 0x1aa2744c895) (leaf 0x1538f6))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x10960b264)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x12b826)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x11b806)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xce19431843) (leaf 0x12163b272)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021c434851) (leaf 0x148689288))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xe2dbe37a)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x14227c4e89b)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x113e2026a)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x610a212422843084)) (.fork (leaf 0x15623c45883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x102151) (leaf 0x12f8ae)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc758730c)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x130e5a27a)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 25 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 32 3 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfa1b42682d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xdcdb2362)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1722844c889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10de14426)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14622c41803) (leaf 0x14b866))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf75e725a)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xc05792f0)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x128e4a276)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x10c175) (leaf 0x14685c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe7dc838e)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de3ac678cb)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13783e)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0xda1341680d)) (.fork (leaf 0x19e27c4780f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1035ff260)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xcf597242)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13766727e)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 12 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 23 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xda1ac3284d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x10ca17) (leaf 0x12581a)) (leaf 0x1622bc5582f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x20230440841)) (.fork (leaf 0x1ae27c4b893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x133836)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021f43d875) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12c8a8)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xbc5712e0)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x125643274)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e61cc31833) (leaf 0x1458da))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1288a0)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3ac568ab)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13683c)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x18620c21803)) (.fork (leaf 0x15a2744680d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1005f93f0)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xcb58f240)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xde19c23827) (leaf 0x13466127c)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 12 0 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 3 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1de1bc3382f) (leaf 0x145683286))) (.fork (.fork (leaf 0xca15424845) (leaf 0xdfdb836e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023e440879)) (.fork (leaf 0x17627c4d88b) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x110e1a268)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x5602c)) (.fork (leaf 0x15226444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfb5ef25c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc3d802fe)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12ce52278)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ee1dc33837) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12a824)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb355f2bc)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1388c0)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1a625c49883) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x105e04406)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xd2d9e33a)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x139e6c280)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 27 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 24 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d239454869)) (.fork (leaf 0x1d21a432829) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd5da4246)) (leaf 0x1171ab))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2d44a893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1328b4)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xee5d53a8)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xb6565234)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x139842)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1021c437851) (leaf 0x144858))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe25bd24e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba3544e895)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1358ba)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x73066)) (.fork (leaf 0x19623445883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xfcdf23e2)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xc6d8623e)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x12fe5827a)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 10 6 (by decide))⟩,(bitC h 20 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(prev h 17 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 6 4 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 36 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3ac5686d)) (.fork (leaf 0xda1942682d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xdc5b1360)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22644b889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10d613424)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x10ea1b)) (.fork (leaf 0x20220430841) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12d82a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xbf57723a)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x13b8c6)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ea1d432855) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe75c738c)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ea3946a8c5)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11862926c)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xba1340e80d)) (.fork (leaf 0x19e27c4788b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x102dfe260)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xce595242)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x136e6627e)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 26 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 29 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 23 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 8 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd95ab248)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x10ae0e264)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x102a03) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf25dd256)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xba56d236)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13a8c4)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1e61ec39863) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x109147) (leaf 0xe45c1380)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de39c578a7)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x11562326a)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x12620c09803)) (.fork (leaf 0x15a2744688b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb615429843) (leaf 0xffdf825e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xca58d240)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x133e6027c)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 11 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 18 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 2 7 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe3bc758af)) (.fork (leaf 0xfe1bc3382f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdf5b736c)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xea1cc32863)) (.fork (leaf 0x1762744d893) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x110619268)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x7)) (.fork (leaf 0x15224444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12e8ac)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc357f23c)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12be50278)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xee19c2b837) (leaf 0x14785e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xeadce252)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb255d2b8)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11c63126e)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x13e25c0f817)) (.fork (leaf 0x340580a012223846010) (leaf 0x151872))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x105603262)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xd1d9c336)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x140850)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 27 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 5 4 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 16 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 0 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 24 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1d61b43584b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x124898)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x620bc1682b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x109e0c264)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xf05d9256)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xb8569236)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xe619431823) (leaf 0x12263d272)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xe35bf37c)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x17a2d4568a5)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x11462126a)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x640a813024043084)) (.fork (leaf 0x19626c45883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xfedf625e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc8589310)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13e8cc)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 25 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 18 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de3ac738cf)) (.fork (leaf 0xe21bc3384f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdd5b3364)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb215c2a853)) (.fork (leaf 0x13e2744d893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x10e615428)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023fc70881)) (.fork (leaf 0x14624c41803) (leaf 0x160eba296))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xf85e925a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xc157b2f4)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x129e4c276)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xf21dc2b837) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1298a2)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc6b8d3)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11a62d26e)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xde13c1780f)) (.fork (leaf 0x16224446889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x103e00260)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x122894)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x137e6827e)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 12 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 30 3 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 23 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xe21b43284d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xdb5af24a)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xda19426845)) (.fork (leaf 0x16e27c4b817) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x10c611266)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1021fc3d86f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf45e1258)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xbd5732e4)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xea19431825) (leaf 0x125e44274)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfa1d439855) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe65c5250)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63ac5d8ab)) (leaf 0x1be2fc4f89b)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x116e2626c)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1322240c809)) (.fork (leaf 0x10e18d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1308b0)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x121812)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x134e6227c)) (leaf 0x1ee3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 26 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 79 [77, 95, 111] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de33c5786f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x145e84286))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xe05b9370)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023fc4087f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11161b268)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x5a034)) (.fork (leaf 0x1922a444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfbdf025c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc4d82302)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12de54278)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1021e43a859) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xecdd2254)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb4561234)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11e635270)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0xf616c1d81b)) (.fork (leaf 0x1a626c49883) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x106e06262)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x123896)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13a66d4d8)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 35 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 31 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 24 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d239464869)) (.fork (leaf 0x1d21a432849) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xd55a3246)) (leaf 0x10d1ab))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xda19416825)) (.fork (leaf 0x1aa2744a893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x132834)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021e42c839) (leaf 0x1488e0))) (.fork (.fork (leaf 0xa213425845) (leaf 0xee5d5254)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb5d64234)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11fe38270)) (leaf 0x1b235c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1021c43786d) (leaf 0x146685508))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12781e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x17a2d44e895)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x111e1c436)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x72064)) (.fork (leaf 0x15623445883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfcdf225c)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xc658523e)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x12f65727a)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 20 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 17 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 27 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 6 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 36 3 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfa1b43282d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdc5b124a)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xee19c2b847)) (.fork (leaf 0x1722644b889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10d613266)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x2022043f861) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf5de4258)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x11d88a)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x13b846)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfa1d432855) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe75c7250)) (leaf 0x17a2e45a8b3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x117e2826c)) (leaf 0x1141d3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e27c4788b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1025fd3f8)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xcdd94242)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13666527e)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 29 5 (by decide))⟩,(bitC h 40 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 23 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 8 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd8daa248)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1622b41882d)) (.fork (leaf 0x16e27c4c897) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x10a60d418)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1161f7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf1ddc256)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb9d6c236)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13a844)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e61ec3b873) (leaf 0x14968b514))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xe45c124e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x17e2dc578a7)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x114e22442)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x11620c05803)) (.fork (leaf 0x13a2444688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xff5f73ec)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0xc9d8c240)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x13365f4bc)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 11 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 25 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xde1ac3382f) (leaf 0x144681286))) (.fork (.fork (leaf 0xca15422843) (leaf 0xdf5b724c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xd219c32863)) (.fork (leaf 0x13e2744d81b) (leaf 0x2b5))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10fe18268)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x85)) (.fork (leaf 0x13224444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12e82c)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc2d7e23c)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13c8c8)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xee1cc2b837) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb613425843) (leaf 0xea5cd252)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xb1d5c2b6)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11be3026e)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xbe15c0f817)) (.fork (leaf 0x1a22c448889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1318b2)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xd1d9c244)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1386694d0)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 27 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 16 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 0 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1d61b435863) (leaf 0x141852))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x124818)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xee19c1b827)) (.fork (leaf 0x1aa2d44c895) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x10960b414)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12b8a6)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb7d68236)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xce19431823) (leaf 0x121e3c272)) (leaf 0x1ee35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x148689510))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe35bf24e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x17e2ec4f89b)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x113e2043e)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x2402803004003004)) (.fork (leaf 0x15626c45883) (leaf 0x14d86a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xfe5f525e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xc7d8830e)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x13165b27a)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 25 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1da1b42682d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xdd5b324a)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233c2884f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x10e615266)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x18622c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xf7de825a)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xc0d7a2f2)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xea19422825) (leaf 0x12964b276)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xf21dc33857) (leaf 0x1468dc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x129822)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3cc6a8d3)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1378be)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1a224447889) (leaf 0x150870))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1035ff3fc)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x122814)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1376674cc)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 12 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 26 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e23b4758e5)) (.fork (leaf 0xda1ac2682d) (leaf 0x142854))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x12589a)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xba15426845)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1338b6)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1021f43a83d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf3de0258)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xbcd722e2)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x125643484)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf21d439855) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe5dc4250)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de3ac578ab)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1368bc)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x12222408809)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x130830)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xcbd9031e)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1346614c0)) (leaf 0x1ee3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 3 5 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(prev h 7 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de39c678af)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x145683504))) (.fork (.fork (leaf 0xca15426845) (leaf 0xe05b924c)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023f44087d)) (.fork (leaf 0x1422744d895) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x110e1a432)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x5702e)) (.fork (leaf 0x19226444809) (leaf 0x14c868))) (.fork (.fork (leaf 0xc214426849) (leaf 0xfb5ef3dc)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc4581300)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12d653278)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12a8a4)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11a804)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11de34270)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16626c49883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x106605262)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x123816)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13a66d280)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 27 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 31 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd5da4346)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2744c895) (leaf 0x153876))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x108e0a264)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xeedd63aa)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb6d66234)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1398c2)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021c437831) (leaf 0x1448d8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xe2dbe24e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x17e2dc4f897)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11361f26a)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x2102202402803004)) (.fork (leaf 0x13623c45883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x12f82e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xc758723e)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x13065927a)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 25 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 17 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 6 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3945686d)) (.fork (leaf 0x1da1b43284d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xdcdb224a)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xba16c2684b)) (.fork (leaf 0x1722644a889) (leaf 0x15787e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10de14266)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023f4768dd)) (.fork (leaf 0x12622c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12d8aa)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xbfd782ee)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x128649276)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe7dc8250)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1de39c678c7)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x118e2a26c)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0x2402802002103c0700c010) (leaf 0x13a2340e80d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x102dfe3fa)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xced96242)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x136e664ca)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 12 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 26 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 29 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 32, 80] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 23 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1d61ec3584b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd9dac248)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e27c4b893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x10ae0e41a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x104a07) (leaf 0x14a864))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12c828)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbbd702de)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x124e42274)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1e61ec39833) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x10c147) (leaf 0x128820)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1622bc568ab)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x115623444)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x14620c11803)) (.fork (leaf 0x15a2744888d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xffdf83ee)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xcad8e240)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x133e604be)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 11 7 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 3 3 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de3ac678af)) (.fork (leaf 0xde19c2782f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdfdb824c)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023c440871)) (.fork (leaf 0x17627c4d893) (leaf 0x2b9))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x110619430)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x87)) (.fork (leaf 0x19224444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfadee25c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc357f2fc)) (leaf 0x1161a5)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12c651278)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1478de))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xeb5cf252)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb2d5e2ba)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x10aa13) (leaf 0x138840)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xee15c1b817)) (.fork (leaf 0x1a625449883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x105e04262)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd259d338)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1408d0)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 21 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 5 4 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 16 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 31 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd7da8248)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16a2744a815) (leaf 0x154878))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x109e0c416)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1f61ec3985b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xf0dda256)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xb8d6a236)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x122e3e272)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe3dc024e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1da394568a5)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x114621440)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1962ac45883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xfedf63ea)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x120810)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x132e5e27c)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 25 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 18 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 32 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3ac738af)) (.fork (leaf 0xe21bc3382f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12681c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c2c857)) (.fork (leaf 0x13e2744d88b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x134838)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023f470881)) (.fork (leaf 0x18624c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf8dea25a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x11e80c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x12a64d276)) (leaf 0x3b83f0700dd1b43506605c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23d4728b5)) (.fork (leaf 0xee1cc33857) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe95cb252)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xb0d5a2b2)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11ae2e26e)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xba1540e815)) (.fork (leaf 0x1a224446889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x103e003fe)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xd0d9a244)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x137e684ce)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 34 7 (by decide))⟩,(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 16 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 0 2 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 30 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xe21b42682d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xdbdb024a)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xea1942a845)) (.fork (leaf 0x13225c4a889) (leaf 0x15687c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10ce12266)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1021fc3d85f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xf4de2258)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xbdd742e6)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x126645274)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23d4798d5)) (.fork (leaf 0xea1cc32855) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe65c5388)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1722dc5a8b3)) (leaf 0x1be27c4d81f)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11762726c)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x15222414809)) (.fork (leaf 0x19e27c4888f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x101dfc260)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x121892)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x134e624c2)) (leaf 0x1ee39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 26 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 3 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x114a27)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x145e84506))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xe0dba24c)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17a2744d81d) (leaf 0x63e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11161b434)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x5b036)) (.fork (leaf 0x11e23445883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc214426811) (leaf 0xfbdf03de)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11f80e)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13d84a)) (leaf 0x2023846e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1021e43a839) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xed5d3254)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb4d62234)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11ee36270)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1422741081d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x152874))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x107607262)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xd45a1246)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13ae6e280)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 31 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 24 7 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22ea25ac263051e0dea259c54712921512258c70f118912be36288bc895b2cbc0e28b3089570b2c1ab44a987ca248c1f344a785760dd2252c493102912161d0848484e3084c0f8426d84e209b41b944a3917604342198168894319644348852893f0e042d285ef0b3d1276199832f06f105b60b688ba85e721a443682f685ab22fc0de890b03710ade16c82d506e50ac615882b706f10b9e1bf82f305ce019a24dcd2f1a7d0f361e68b9089330f345c7448f879a2e32241c3cd171512061e68b8887630ec4551447f87622a8223ec3b1153d11ae1d88a9c88d30ec454d411182222a52233c111152511960888a9088ab0444547445182222a32089c11314ed112e0898a748893044c5394447822629c2222c11314dd110e0058a66887b100450a443b8802284a216c4011421109e2008a0e884307f44f943d187a2278a20ec3d113c10f5e1eb89d488070f5c4e943b7938a100c1db89b68833100c4d94415916e1c42209c8b309b5094e45a825281f722c407d4073916201ca026c8b50099102e434850d0cf11026170837287ff2e8c3878ba4879b2e140008b8682d305a445d404b8526012c14d43c993d627b41dcc50f1179022e28e808b117d044e535838114d904465448a8b021f043c2e585cd117e044c462410f9176043c08888bf0b9e23121daca79120a29ea1d9caa5154e04d609a813f117217b445d43b1952e0e4454c420794b2295c47f8a2e818b0314521400b8016294c52183ab00160eec2008a53040e281450a8a27001610040fe8a53040e295451d8a3d145e288c509840914050eae50c88fb1435081e52189fb11ea27f2005c40b040e100450b83bb14120ffc4fc83d113d20ecc1d883b507720f241d5800b1a7a34ec4bc400b8016261a1d5c3ab13290f261e4899e87730ee44d643b5876a26f21d8c3b113990ece1e689da840f10041dd81fd07a20f5c5158a2d143628545028a0713fa27d44f189d508260edc1d989b5136e26c44d282071345104e4e2855b1381102e20083bb03fa28fc5208a2f080a289c50a8a07081327cc4f588f113d910165178a1911f2286a201c40313420df44d1440387662692200ca0b071a28321ddc1fd07fe27da0fec40108060eec1db83b3138e27244e089b5136e26c44d281fd1345100e1eb89d688030f444f243ff87fe0f5c1e689d887ff0f444f343d7939e000c4e843d193ba0dfc4ef43cd87620eec4e543b1876a0ec44dd43b587720ed44d543b987920ee44ce43c987920f3469d8d3912ed0f36005898487930eac4c943bb87620edc4dc43b1876a0ec44d443b587720ed44cd43b987720eec69c8d3712e90eee005898287730eac4c843b787620ecc4d343b1876a0ec44cc43b5876a0edc69b8d3512e50ede0058980876b0eac4c743b38762265c1d983b51a6634c44b743b5801625f21d9c3ab13150ec61d883b31a6a34cc4b843b3801625fa1d8c98d075722d44c4400b916225ea004c009127a002a1d3c0091276002a1d0c0091272002a1ccc009126e002a1cbc0091262002a003c0091232002a002c00511c2001a1c8c00511be001a1c6c00511ba001a001c00511b6001a000c00111b2000a1c0c00111ae000a1bfc00111aa000a1bec00111a6000a1bdc8b7116623321bcc8b51162232a1bac8b3116e23221b9c8b1116a231a1a8c8a700150d2644b800a868f225400543199086002a18ac84100150c463918006861f1c8400343038e3a001a17ac71b000d0b5e38b8006857f1c5400342bb8dde000a155c6ed00050aa637580028547178c00342a18bc2001a14fc5dd000d0a3e2ed8006851b175c003427d8baa001a13ac5d3000d09a62ce800284cf165c00142658b2a000a131c529000d0986293800684bf148c003425d8a42001a12dc4fd0005096627d800284ab13e4001424b89ee000a120c4f3000d08fe2788006845713bc003422989da001a113c4cf0005089626680028443132c001421f8992000a10ec4c70005086e2618002840f130400141fd897e000a0fdc007097a00120fac007097600120f4c007097200120efc007096e00120ecc007096a00120eac007096600120d7c003096200020cfc003095e00020ccc003095a00020c7c003095600020c4c003095200020b3c003094e00020a8c0090946002a0a7c49f0011052e24e8008824b126c004412389320022090c4830011047e2408008823b11fc004411b88fa002208cc4490011045e2238008822b111400440f98886002207ac381001103ae1bf800881d30dec00440e786f20022072c2690009038e133800481c3099400240df84c6001206cc2610009034e12f800481a3097400240cf84b60012059c259000902c61128000813b0884004409b843e002204cc21b0011025e0928004812b048c002409382420012048c11d0009023e08d8004811b04640024083822e001203ec0eb000101de04e800480e3026c002406981320012032c0970009018e04a800480c3024c002405f8122001202ec08f0009016e046800480b30194000405780c6001202ac0610009012e02e800480670164002402580ae0012011c055000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xdd4272852e81db0e041c580f101d913fe1bf84fe8de30dfc29684fe8b030df4297456586fe021c03344c38fde1fc42c085648013002426146ef86fe1322269c00909a5129624884a48ddb29642bf8a568dd70c9449183268dd3019402d83228dcf0ca447983228a9315244a2854e824f0e441f8810302ee03dc093409f871a027a315c62b11750f7e1ef88c48ce719cc45e46718ce222f2003c0070dcd18b631688ba85ef0bdc46046e580021bc21ccc399108d1b7e3f588c487430e8444c46dd800a1c9a369c7e9118914ae1c6852a8d8f1dec460422d800208b21cbc38101d90be617c88c085f70bec46042ff85fe23021c1c39707050bf617e88c08bcb0e442f2469186fe019a309c37d004d05be0b788ba8b3f0f8446243e987d223121f3c3e711890f961f288c488930e44093416b82d622ea0aec15d1171055e0ab88b882a7054c45c415982b222e20adc15b117110b61c0859e836f06dc45f41b9837222fa0dac1b5117d088e0038222837706ec45f43d78c2622e21d3c3a711510eae33788bc814b11240528a6114ae15fc52c40a58d2210b452183ab085a290c34880a507ae28d450e84270bba0f2420e84030c6210644d788e713610eae5178a3307560f5a052ca19014a286a291cc450a46311a0aac15511711b06444865d0b251ac64628475118a04341dd46a78d7614342a54695917604040bb81728c732b6c31c8adc8c6318c44e1442d885a292a304c6091a091a4e3048d028d2310b452643c9879227ba2eec5dd13fd1a3e01a805705291a2613b827b106e203a10bc8bf0112085c0d946298c5222ea33ec8bd0d3619ca18cc82b102e0c6439e46779036207c25f467599c220c4671466d97ea0ae45fb466b965e1a7c5984667988a1e4c62340d98526036414a46658c8606741bd8663800a0de232fcb6b04222da231acb3d167e2cbc5988b23122e2c6a319c29b11ca0a5a2c6c8bf08ea02040d945519042173a29dc8c1093a137646082cb06b60bfa0b8c17111751346431886111a1110e41b826b101d10ee23a81b2884317bc2f98374880b229426e421184221b7c45f434b86961e4c46044018bfa17fc1ba43e387c623121ddc4370b190ed61be84d0876317e42fa837483fb22f433b89510ce5044e45e88670223169c33740c586620cb4467400b876a18cc1d8811107a22a1c089843b0842002c0fe83bb0802299c52b8a69143210140628a1b14b214ec4f640c593e6281c0628a1b14b215444fe40c5942a280c5098a291476031452744218842288c2218207146d10ee2218207087628ec528800b14d118ce1d98ab0876b2b14561863315660ed455a463387a22a0c233847f08970ecc55743d1889618cc2168a5107a210ec51e463394ca10b45258a4314c629644808a56885b0f4451c8a37080a0f5e1db8a1e87a30edc2108a24876f10b4319863507a20f5c31883b68c6b0f244f846338bba2802318c9bf09d22702317cb77000e2de2313cbb1000a2eca30dcbbf04f62f0230acc750f7631da308c61119ae209c66c46119172335c2158cd88c1334042c58cfe8bdb347c1d38d20887b349c0048d2888771084514843d0bba0eec5024421887617b41e484208bdb177450143ff974a0ffc4628251174506ce0d988be8bcf22f443385e38b5e19ba2f0c10302ee05c22efc8bb02f600fc0b645dd93f6022c4fe45db97de300c6028bf517ee2fa44958be08bb32304166822f05fd175e1bd838d06f11756433864f10ad174e06d83788ba3000413982310459173e40a89691021173628386788b9719d445e45c99042204a181c31106061f4a297c52f09aa134227fc75b0a0613fa2e0c7bd0e2516de087808b0d1206ca2dac52d0a5e0dd2284c50906fe1d6c28884c88b6322f4434867084eb32ec1fa8cbc848322ec315827504820dea2d5c7d512ca1f5a2d4c66d117909d645d855b04ea18aa2d0c2c5057a0de22cec8bb0db6170c2ad459b8856012a2ccc8bf037606cc0408379038e0704467459781020de22cacb2f16621ac445e43518d920d44259459390a225ac42b440985ba10220dec1bd117d1646408895b102d163e443885081a30c7c06883248b1b093c1ef458b90ee22f22c4c56d04ba161e2bc837a8b0b042c0d9426b8e521cac1ba412187de0fc41bc40ab814e02ac1b9411f800a048408f826a84bb15b412e85688b071de446045818b1e164446845658fea1fc43f787f306f616242c588d08ac332ec3fb8cbc8abb1e8c3d3837a8ab7189c45d4559918a091c1f7855787d224241f14553848e0cfc1904529965e073c598452789c61faa292cd0708f63422291c79b0f2e0dea290c90702dd147e3fc87fb11a114765708af68a2b15ec2be84e28a1f25042b944fd8f02230225fc87f097d13ee45d8173121205b227cc7e512ce1fa227bcceb073233b227acc45066a311a279cc19185913c66408397190513b668584ec89df1a4c45f44c5898a3452276c4c51a25131e26388c089d71fc43f788d089c7220443d88d089b71f9c46244d78ade24fc2b844d3913e220436c88aa899f1f9c46244cd8be2228440a44cb8f76139c26044c98a5a13fa263c2fb123e0bf21f9ccbb07e632f2262cd0f0742344225bc75f096d130e44e88aa898315a44a4856a897f221446844bd9146205a25dc25b06e912e62f58818896f1d741ba417382e6)) (q (ReplayFast.packedGroup 6 0x330c66283f3195232ba427c27904e6208a162c2c50521063656d818d15b9212e462810307e212a2350cb2f0d422cc2424c1030891211e6128403987231321dbc8bd0ce225343394207876e081c201484590ce22f2421c06f0f2521065ea8be88c8b2b6c3228adc88171b14205483f9976201465e4835918201bc19984c682ff2b6c0bf8adc906731141a28c46906322e41bc879300621f12415cc9d195d209e56d864315b920965828b0c8d472cbc3518b308abb31142ae8c46801320cc00443ed887222ea1f5c8c5036a0f9c1f6812107d6070c467427f850209fc1b948238342068c1b9481d95b618fc56e4479910e11e4462469d8d2e1a72406c7bb09ce1cea404c42d06e90a7e14f85ca90030dd42d1842c8d3b1a7446847ff987a31423fecc5118c11fee5c9823d17291fe602387a08fe3108440847ed9966330a1a5c34b06f11fae670843919c51fa634d837a8fcb1f944624215842a233a3f3cb0d16451f961f5842f07cd1d463e8829f0fb117a635f85e88e9b22fc23a810d042d09861d582610b9502b63a8874d11a102a605480ad06e508f637d823d11811f8e415881b102d06de0db890703711f2e128878d063d17a62f486b68f63117c3d847c59172055c481815c8f87230411c832f05fd1c0e45c80d90f26055a37ac08b011215a227cc6f50e061b9216bc4f91189090639b873b05ae09022cdc38b07120dca131c04b0b36209c45c425f84be098c2b7430f8fae0c3c3e847c18b5a19c23dfc6b9030f17c435b41818302061c24e47bd8fe61fd41bd47b790ce214a0dec8bf037623dc0de4521917614840b647b18b16214a3d7c8c10f321e4c03784c68f4b022c28c8322845b08bc11647a1805602b409686128f3f0934116479d81ee056a0d5c1ab03520dca3cdc02f0e2d08ce119822c8f3305dc0bd849c8f2f041c1cb4795872a0e4c1b9415382a624340aa479382ee05ec1bc47178476109414945578aae231238ac8b9006a05ec0ac45518be21542389c86510a51c4638486e48e1f314462984f518721c1660d8c248dff326c6564483991e31b424146e39892316a332cc211875197e6108c348c5f2fec608462797a22f9230dcbd117d51846317861a8c132cd45a44605966a2d3a2f6c0a7163d175e5848b1e89932c245924045808a2bda007c00f15a5120655c8ad288d3003c566445595722b3220ec3ff0cbe2ff21ffc3ff0c4e2f9a1ffc3ff083a11542408b9a87ff0ffc5e9441d88d2107438b8b6088d3114438a8b4a88a30ecc3898b368767029c3888b20814f029c3878b0a814f01143828af8808b009c2348ae2804f003c2288ace801f11141d98aba801b003c006837d008a09b4013406786fe029c03681a300cd125e16287490ea60af42eb44958c7e065433244678ebe14041bf865b0a3213221bbc6e30c09086641f86fe80a70864029405186ee01420e9c49703a50b2624a82c880eb125403a43b7876e119a201c3b7148e100c3088a5e888b0edc22285ed149113de27b86088c6318c4304471b89ee1c6a3c8c6310e351e3e65c8cc88f0f32dc66447839972331a3c0ccb7198d1dfe64a8ca68efb3254652477b98ca12623bccc4318ad1dde6208c568ee3310c62a4767988231523b2cc19185d1d3e5f88c068e972fcc603473597e23022399cbf318111cbe23e8bdc879b2d541e6472d96ae0f32393cb2d16811c965958b408e472cb45a1472195fe2c5238fcb01162d002e0058aee88ff002c5764467948e11121dbc467076e2882233ca1d146910f668b843c8897345c68d40a5814a2b5a20cc0a515a9002e052800b15b10f4620c8abc814b1c7c225847f08ce02941e88a848e3f1064560471d88322afa21ecd190879131668684c48c1333f4304471b99f61822349ccf90d251c6667b869289ef335427b463199a613da30acccf0c61177666685dc893331cc24c448f98e2123a278cc6f09e2185463d44f189e2321a32fcbe30c4f0ffc5e7447d974211f2235cb9f08d511965ce84648c372e6422a43ff8902186c3138b9707fe2e9a313c6271769186e30d8bc2879b2d9c1e6444796ca111a213cb63084d18be5af841c89031c5c240862f16ba197c5b6462f8c5e2dea38bcb470e2b2ccc389cb1d0e232c1c387caf50e0b2b7c234cacb08a30ecc55b444594ba100a1d9c611076611a42288a7d14b611121d9c3b31551184652285ed943a28c21e4c9b10791126e4d783c8887b126c21e85ed1a4910f621e8d2c8937126c30885ed1a45184621e8d2a89ef13dc674861119bd13de27b8cf28c6318c4673861119b918c627b8cf08bbb1774672861119b5177627b8cee8933126430a8c7e893313c4645448f891e185463e448f89e23222241c4830c2a31e2241c4f1190911f623e848307fe2eba241c627177911f630d8bca88d711ac23e83ff175911f63138bba88d7186c5e4446588ca11ac1ff8baa88d7189c5dc44658c362f1a22ac45508ca0ffc5d444658c4e2eda22ac61b17890f361e684550cbe2dd222ac62f1705111e24c84470cbe2dca223c62f1701109e24784270cbe2dc2213c62f16fd1076241841d0cbe2dba20ec62f16f9106620c847d014a2a04232441987662ab2201c40308d611542238a7e88070ecc55543c9884e17741e4841d0806106431845b38b6622f2379c5a70cb210b2297cc6b06c631a21c0c42104d6) (q (ReplayFast.packedGroup 6 0x231226ac1d909a9241e0d7826b047a1b92258c53109610b5645f847501020b5403b83228e3b124c38e4479911622fc4438479120d1e763ce88b893670db41378356911b223445e480d86da20324d8c5310d9a15ec2b647cb88ee1f2a4b3c75d0e2108ce1c4824d046522ce3a485a10ea618c22b2ccbb197a09d44b340bb834602ec17085648ba30e2416e824d0ba10f8646280cf01c60f82039c3b900e51bf611e88b30df91206308848090e721cc45f49af910e21624d6c65710a526ae2d283aa935322f428689a78d8a179a4d2cc61091d268e02386129343219442c48558eae21a43278854933f02bc06144d58f7a16b43e943d7917213541eb499d8b4e10b24ccc8bb13321eb24cdc5030ddd26663848240932f18dc3164873841a0b521d3c873074d257e45e895f0755265605d86909327082c45d49918a5e1df24c7cbcd17a926362b088c493170b0416188ce9313009c022851d02fe2b1a4c3cc4d130b248c62e84f093071b8c5ff41b7836e22fa46bcc97193a32d43c78791098a231c276871911ae1852438c871074d1ff661e87fd091d0b0e5fa82c317ed24ae37b86e485832fdc1608bf485170a2c5fa46e397ea24ac5fb44838dc6120a4c0c8cf086205f40b6497f8bfa203a4bec8b902ba23a40ad497b826204cc1b94979905e25de1d8880e92eb16bc41087d092bf257c2d4497381c20de24b8c8bf163219ac4b7cb231671178601984fa895b178445d43e782f6057a1efc529095a233a069c3df01a60f9a4b5c02d015518d659f863516322c8a351c8c50f7a1b4a055c3730156184a350c6a10d460dea4b3c3f9119d161645f84750b09259659786ad1661246e45c81f702ad066e14b891b0529065e0cb819b119d1a3e06c868f06f1255e6618c611966123c4aac91f1941253e48d82fa929b231421983de92930fec3fb88c4928f09443734921864a248419148ef91820bfc47782f8928b02241924943900a000c1bc493f8fa6253c3ec493d80060cfc1bc493b806e0552475c869075505be45d816f11d605c235ec4bb04c11ae60cb819b0189026604c80c481e722f407983ab10cd19462d9815889771ae435e8156877b03dc1f883bc844b089415d84ba895f2f846008bcd0c4d069e25785e6833b19440d388be832b2b6c56e8195033a0de249cc089063d161e2bb8586811f05540478156926f15b44a38570926b08d414d4931859a0934116492f81ca0de21ebc8b90b5e20841eb48a399561e043c884c51966330c30a871909da228c463477b805e04cc0aa471d891a1c4a33ac8bb020605dc0b7463187220dea27ec8c109fa1b1a1e8c675159222ec45c8ab502fe0f445688ae48937126c318452f8a5e1dea241cc8d0a5e120a2eec49b0bb913c629784f08c2319d438e44658ff61842228c7fb08c90f2633a83c908a22d3a235c7fb08d51cbe3fd872e883319d420c49298cea0f42007c3c90cea003a052c67501490ffe33a87fb07920ffa2f6c675079217b21d9c67507920eca20ec3c90cea1fec20e8c1088d30f2433a8468924b0f2433a84511691011633a83c90089009e33a83c9004d111633a83c90889081e33a83c9040d029e33a83c9014e2c92390c00b0e411c7e005871e8f23126c3c844f7893613da38dc49b0e35185624d86148eff32343bf477d991a1df2247c52f091d12662978c670931248e6468c90923f3234649491d82160e5a48cc3730812093418f44b18d7612c209bc13702760dca487c8c104760d6c16582f6920f231408681ba920b23f40f849038bf6110a480c8fd119923fe31a8b03161923ee40d881f11a11ab635786ad06f523e634d81fc91eb23141bd87bd0e0e136a258c6d70bee1ada128c251096123ce3ac875b06e923c646082cb093a131a473cbf5092e2fda472c4e710761cda470c3390682233a46fc27304f20dca46eca590afe295a299ca190a66286a423c8c1183a13d442348db917e11d408681b491b31ef43eb48d7998633142b08cab195d235665d880519790ad61e48675004e1474022863915910ace15982b5119d234e45d820b021a05c2466c64f0cae22fc0d3820b03e112ae1ae84aa90d7126c65a886b0f1e1c6c30a88cb898a1c6427688c69193100440746518ca222f2461c493091a164a44ac7f707fa231223fc8650dee1f42005c67508fe225456387eb1186002a44ac41900151fae0bf8ab28ceb29e42d98a7a893719d44628ce30fd622521e4c8c90792136424d48c99172126c01c83c8918f347421e48c387a2029245bc6391569096e12d82550ad10eee1dd88c4900b2014401837a916b04f409f88108f3b05dc3ce451b8116146c1914439887210cc40b48b1848e0cbc37348af849e0db4194485591162152456c3b90a1a0bf2455c88b08ee0ca2454c57b0afa234237dc8c10df614342c144fd928a13f2453c3b90a1a131a446c88d12861f02452c37b09be1622120c8bb106e139c1d88240913f15dc289856e913300a401e8612912f145c3774009910a002244ac83711751f0645e86990f81223645e86990b5a172a43cc57b0d86153a400c7ad1176043439f874109d210e40b447ad906e139c39b45b986ea0ec42dc8800851f0eac147867286d30da43d688c08a8b00bc309423f847e08ac2a248778d3e0eda436c0c508c20bfa04ac3df07ce091c04a8378860f0c1c182855690d7) (ReplayFast.packedGroup 6 0xde4452cc45067e311a44fc89f1149225e6228c47106624f42ae45038a06225a46cc1d903d216b446c46f98df22832527c6f70e161b92526c2f50e8118fe31f864306f5259e37b8966949711ec2388858949307d40f485870ae6250444f4a398e161cf212ec26b04b9284e5978b3893330e341bd454b8a9200e401d425d9176139c3da825d133100ee51c854a805300a401d49d18b66056a3a0c73d12821d024e2c8751119193632688968e8f1d241bd46dd89ea306a28fc51f0db91a6634d86990d3a1d1c1bd4989918a32a465789d08e331c64276466783e62412292c5250ccd14ce50985331311235e29288d691471494451486b8a4a21aa15aca130a660ad2317c9c50c5d0f262998a1307911d964e2876489e72714279400f8a66003a2f6c533142617b21d9c53314260eca234c53308d124962998a13124901162998a130089009e2998026840f14cc103451d94261472053ca130a66029a390ca130e41002e509800b15fe2c5a262c525098913b629284ec948f271460a4a4594262bf2520ca1315f528fe4e28c169417282c14d4a3d84d624aa287c50f0add184e3da84e50e6d00ee01d861294170da450547e98d321fa2006c02f001928ee28686bb0a62161c2a786a7007228e61b48292946f00bc02148cb8f6a1eb220ec27d0546136a1ffca13138a14cc1ff862f143a107238dc5250e36232a402c997071a201251ac5b30fa528ce4e4815692772724410893b117128c64cb859e929b11d44a64a2d8b4e21ba302c605084d28a645c8037145128ae43389ac945322e40788a27884a0552512c0910379288e45f810d0379288607f80ef072d287e2128290943b1b8c5f045258a4a28744628d07111e3422292c525117d287668384771a111c7e5098afd0e3d18d659486348307228442b41818302060c062429f85460a7a50dc08b00fe15ca50cc69f039a22fa50bc5fb025e22ea25ac3ab096a19ca50ac0f10f2d284e578819d15e523fe45f8b1b164e23fa3f6c61509e21fb24f4cc4d13d12846249848d10b1283e4aa8cb2941b1fcc3ec44d98c4e0b4630484648073136401c88b880cf021c1688066941700e42a3409d917208040f981bd038202741bc803502ad0236046809703790c9e19388f70651282659781c91661281e057812b03ee2332502c1cd16062cc4586896e940703dc0ac4a0181460d5a4ffc5331486237401344458a6611124fecb0f164627524e6c089139927ee41e8bec863f0dcc043831e888b237422249f991fa0d5a4fbc035004a05624fac5fd0859247e1ac891e8c630cfc3d18630927311d449c49f3866601fc37549f197ea16845fb45db9806176c5fa8bf713ae2f543a4896513df109c59c8b4c93db2fd44598bf693d7024c1bc49e9930a3272496c31f125a0c824f0c9e110a1279e423898493cb1274458832500fe0de24ddc61b122d19f633e89ba93c70bdc03282fe8b7b16f431f86288ff7230428689e28217042c07644278ff6109a232c7fb08c9111e3fd84468e5b1fec39643cd8ff60f321ffc7fb07fd10763fd841c93c72304434858293c3258442c49df91820de424e823505f9277615e873a8e8716b42c342b989ce20dc3d6874304de0ae414d45858b0a068445f484388ea020419146318c620de240cc83707622062343c82d102d1a0e19283230f7609443a0460f8d061a1c2b740b7917a14343074043816e010c309445d85fe0bec11a884288b7116c22e89c093b7170c3794977906e25da4ecc32900c20c7a237c46f08ee215a463c5310d761ada2adc1af033222ec273855a8ccf309461f877913221e043c884c5118e13b438c8615198632cc4aa89a518a21c3c3338c30904b2cf431a866b1049265e4a4889506f1138645d84e1132d1ab635688bc8c8f2b6c3238adc93af2fd43a98bf693ab2cec58185d6928722544a149d389c21d4c39c49d1997e158231bc8bd0a0a196c1d5462b89c218dc31549439292250a041c8bf041a06e404181b28a3314642b449cf8d960eaa4e6c20d03652536462810d1299272e32c865b06e9101e1f684071029272621588211171271e0448371063d1fee5ad86cb16b102963fd80a5122a2b42052c0a515d1245656d8add1592245456349c5981a0b8c60543ed87da270e41688c48a7322f443383aa84d322f432b88690a1a16cc35d83aa84b309641348374889b162c22688568a6f14dc29c8374938305f40bc88ce92b3205c4ac880e937f22f4434864f076d0eee46283bb086e093c499859e93570d6c11d804a8c1f22f443486c50cb226aa306c60d0c1e0eaa4decab5090222e45728ae702fe2b1c22a49bb851e0dea2adc8bb0762156a0c3c8a10daa14c40c349b99142100436a89b78a621ada4dacc4d189e199c618865e897320dc25c4581831e160248fc35f119d062e479892a8307060c0c5849c8b0310842c0491797fe19b425747f190ca1dfa393c8210fe11c8e3938723165e2cc45938b1b122e2c62437c8670fa100460088015081209241b6831e8eff214c4b1885887d70fac45f477d89d6234443787d28a5f14bc3bf449989321dfa228c4990ef9109e21384508833106457447fb814a2baa3bfc91f0efd13c648f8ca288fb13c46248c5e88d711ac3fd847d17bd248e2358bda907b11ac5ec44f189e2248a247cc63091d0fb641e83ec8d971b2c45e4095812a)))) (q (q (ReplayFast.packedGroup 6 0x203c4e483c7013a1f3427c8ab51252029438f8a4516221c8c1e68bcd0e5e28bc22289bd148223fc5a88447107a2fb43998b1b161a2c8c2ed8a3f0eca285c0ce810b0ba20fcc28682a711fa12240a588691862332c4da8293022a00bc20483570f760dc41b58a43158a0f7c46e89fd169a109c5ea8ab9148e30ac61e87790e1e269424c88a309e2261436e804b057322ec564817f07fd012e149802f0096094415c404b863e0dcc204834d101a021c05d804b136a1d4c19186e90c620bbc27e44f986c60d6c3fd43c79172285c38e86590cb609ac0fb8a07006e0d84553891b1176023c148835506a62b944958251057b2a8c194409d992e22e428682a719560fb4249871d0cb2196c13588171392203c50b819d0912052c58d8ab51252029438f8a4516221c8c1e68bcd0e5e332c5178445137a290458688ff16462d44223883d17da1ccc2ed8a3f0eca0af40bf874d14862b1446e89fd169a109c5ea8be9078e1c740ce84751212082c0d9808b0e9a22e428682a719560fb424986590cb609ac40b89c9101e285c244814b19962b94310861f125613041288731159a02721e3cac9124a11944dd8a4714de0f1c04e42bd956a24a4052871f148a2c4439183cd0e5e28bc22289bd148223fc5a88447107a2fb43998b1b161a2c8c2ed8a3f0eca0fb4249871d0cb2196c1358817139222e44078a17033a12240a58475199622ec5638ae508aa24ac27c8ab104a22d342138bd517d202745238bff057a0b04161808901060f7c30443c7878a32ea04ecc9708ea30ac5378a99197632f460d83c707f60b2c54f809d0666210a15ecbff15820af22a6c2cb06b60d5a153c3ed09261c7432c865b04d6205c40f87e3101e21a45088a4f15ca272c45d82210436281c43c854c854b22e44e888bd086e0a9c15288bb136a0d8c1ad87fb0dee2b9638e84930cb61964571c26b12ed2b8645e864f15a52b7e45c81f7025615644184ad991be1512373c2470dcd2b5e45c842503ee2a9c51488de940b22f445f864f15a5245e12383788483145c120455b91761b6c2ad44cb8db6132a28dc6e70652146c3dd84c08d2714740028a05032918265ff891711ce119440e860889db13dc2ee84c50d26112c276843c816b0dac467400d816a00320cbc19706f128560948a1495ab22844d64ad3892612344348852959f19ac58d415d8f8a05742d987d0959b291c5fb8bfe95972cbc5988a538392294a4e8c49313a12b165178ab51172290c46e85328dbf23143f987070dbd274646288bd10d222e41f6848d10a6216454884a1110209ac3438a4f0fc6203c4bb881f1396285c45d821b0442240450386cb13a215222a6c51509c61ea42a64a0186e22802561c37112892b064eb896483bf07ec0ef81f511e92ac658d8b3913aa2ac44b24663965e2cc44b281cd0392198a536ccb30f1e15845364abf965e2cc40e681c905612a3640a8a8d101d07fe0bc81fe957b13c46594609949218222e3c64b0b8d2aee40e88e695732ad445c89bb08ca18242eb88dd0a651d1e5fa8bf713ae1d1a55bc70b11c92ac6413851c93772f344dd454b8a1a15ec361854a8dc722e40fb8a26895f291c37184ae8b872fa4549455b8b86156a557cc45188e0cec1a188ce955b0b2c06286ea944f22e401b8a2695570b2c0628328949b0c445264205840a07c23bdc8b9084a1dea554cb51088d265e65d899719792a9e01b8a68954b100440a4aa393b225ce02b897295432b9452049839392205215ec98305792a7e65d82750aca0f14062836b06511e7e46f879e953b04c4085431f88120c7a54dc20d03e12a6664b8c31187a1de44c88c250e1e30e44d28c970a4a255465d8cbd107e235c1fe8a97912e261a54ac27b14d12a4e5ff8a46952321a432d8852951f00dc48d4a8d84f62724534495d988a311c49e83430676065a409c81312ba205a545c8b917ea239c142828702ee0562544c51d161d094e1288252950f290c46e80a6949314742eb42438596127412145138a262922542c5dd0c5f1a4c27644d989b218ba541c60908ca2a0631389ed0c5d0af655a88b9057a2ffa53fcbd717d118c63d3863094f30b2c4fc42bd97ea2fdc25782bd0e9218fc53c4a7d9872045e5ff8a47184903e607c811702b529ee284837a94f3119453886088c7f2b6c56e8195071a18fa3bdc77b117129be6188c2b14dd165e61c898684870ca419282430b2d29de5a6842694eb14745878b22925f0ca44ec892e94e702240414a71945e290c46e85ec94df30f43bc870f132226943c08955196629b666189f58c2a1c6a4e8c5151152217c42c49b5853623a414c48059976201465e462b8c5622ea36ecc27187226d436e8c4c83ff07fc0ab45c78b8e26721dac53706ea13941da45bb8ce619c436589d08b47168c2dd89f48a3329ac32f425d9176097427387b50a3129ae313862e94d30d8414949ad90d226b2533c26b0c25178e45e88750bc529965978a1916610ce643d885881af01fc06b8339013d27364e688be94c72fd40568bf6830f19740c34a618e0e1d2439c4a5f8d5223424afc5870a9116762d7895e84831eec45d83b109ce1b6c265859d0a2609ac1204a5d917a143408941118a1a21d40884a5b85561eb252cc5f50b86267252bc8e717fd29563dd8371113d1c4637b871094a728641bc4a518f721ecc275493d9066) (q (ReplayFast.packedGroup 6 0x306060815494cf231423a855893d7127419342ed85da0c920a9c1531171242e45e85af13961b1429c44b182e200944f543e9914212c21f2c8c507d2242c1f2405b80c6016c0da406180ee01840da434b988e20cc1a54a5f8cae219c42b49d7917a219c446490d808205b22efc8bb0426177a309c8c106ba01b417b46098e56184a104c82d0c11035610480d50445148629081710082275a3bcc82d12b1112e5ea844b0ef100960b8802502d105ae486816a94b30ccc17d49e3904200dc45c497393c625cc17f49a785fa0ee44d388bc94af16bc43387d692c7258c34085ca8ef330fc3bc89910f021e4421e87190c2a330c6598955134a291e27a8c50926b020c1bc470d84a21c341914463819e24d21b2c8c106ca118c11d82fe948b128c0b88025012929060538a76947b0ee443b88bc91d7313c4c241b7917e02240db463391d622f214bc633052d05be45d879306f2040c0b749a38f2605c21a1c0631479065e1a1819693131e640d744ed82ee04040b8429f9952327c6578989198a13b2130c261053e0dea032c06500b60c92038c07100ba0c92136c37304da04dc4d149b7917604ac4db494f9182253c17c4a3d918201dc4a78a3c904b2c3447f8b29104928fe00e801700fe1274192459d917a1b142ce4a3d80ee018c17c4a3784760c022c0c40912710ed613583b482970db412789d8814f11143088ad115422c3c053814b117907fe0ff88b8871f2314126838f0b01285e66181958c2a0652509c8211021251e65d8cbd107e0ff444b471f99521f7465543c987660f2238dcb1b0e3d0f661ec88b8832b228438d418d8646094441684da81bf2b6c56e8195117218e445d818d01bd085e45f8101042d0ba6444847b117e022406842e585ca0ba44a38a0b864a1eec39b4a03917212743cc8a028aaf23142cd8556940b122424588ce93fb22f44338670828313440a045e59956179446249f790ca214a36bc8bf021a10ea2f4c6d70bd111e64298859033a11e2238c08708e127d6279876693af04041bc49b7938205c210ac203042925be2d987968bc714342f146bf8cae21a4429456b8e16067a1fac571129615aa0c2c6bf136d037e0c283788167037c05943a190421f42159c3f907ea233a059c0b30b3d02a605483568383070415942af86f20ac402082ae82830e844684139828204e239ac101037d11c645f8471021a06ca337c96f14ed04e609c837284cf21d42d3850d0d7619ba113c22704ce23ca350cbe10e9e1cd45fa8bf713ae2fb43a4883d0d42275659c844693a32724409479f8f3e0dca2e6c69b0b9926e63ad89b8913f1b5444f49cf8cba22240c149c78032005c00d8830937b300c3aa49bb9836197a4c9c2d10cd622f22f6c8bd0bda19ac1684971951e22e23a2c7c50ca2273a34cc7450d3125361b089b290d721ac628494584d60aac39b49439112230a495c7091195238e31f83fe88972fa408b443d889610f2302c69f0b7515a647188bc867f0b7c19f45178a2e15a21e4c605159e0f22492c6bb03f9228e128870d138d0cfe1b888a2832f0cfc0cb448f989a123a484c92317d9241e627848e91c7143435d828e914711cc4a2488f8ca20eaa438c08f092d21ae3e68c3c8d271a4c509463d92e229da31dc63b0c7a2342088c8bd0ca61aec08840f581ea233a406c20708a91f3660186dc8c931924463433b95260f1c4eb862712ca0b420cbc3450676065a3c7cc9f195e331430a84f7089610f431785dd197e33041f98c970dfd1d9661f8c508d272c6c45f8ab10d262752073c35906ae039c4da472d9976250c65e45e589e2235c65983f319861e3c4fa445d8b5a17920d7c8c106ce11720c5c18f035e062a0c3c6bf030d168e32985a288d71cb423543cd879a11aa397c72d0e5d13161e6872e889713142254755947e1d92388ca3f18551b7651f8c288833106452240a5814a2912223cb53088d1b265738a4088f711dc462888f08f622fa2ddc3b70b751a0e49086828b73272c2dc464d8eaa1c42325c9f7117116064a688c48a57059c2c044d583d213520cfc19f120d0e9e36483a68953192c52c44078a021932166c9c9080d096625488c484670b34119404d89d2013207dc5b301f501ce36e884680b3016c02c80728443088412c400d82660032232c52b08c91ba613c86e88ea7295c52342c5806a0b12398c7ab10e104b6096812906e51c7e49284648dd304b451b43a78f560e9a372c1b300be06ea14bca0b052d18c659c86048297052c4fe44278456153a1e4c3c9084d18263868a668b8b17143794595965e2cc42ca8a5e8a3b147426445db8bae18fc28e41cf930a073a295cb03124913e62c3852a89db1854276441583ca07ac0d944038806123a1ecc15b11c605621e8c3d114810f1e6008a46839f3274278886a8097012c2468ad51179071610581fd036a073c0e288ce870f28f4200434d8f9e204a177c38715a904c645c81f7026228a2153cbd50b850a960d1891882972b3c59c411b8246046c467409d84a21052025c2a517c22b8424688b913a2281462c847519ea2d1458188bd07da1c74249819d0cb61964135880f102e285c4e483c7013a17443e6810b00960d4c13c88df063e021c12883d90dca06cc5728992809722f424688b913a228141f684930e3a196432d826b102e2c0c5a28cf518b22b841528be108ea) (ReplayFast.packedGroup 6 0x1ab60ec86ac8c5b23cc5694043979a010a2f4c8a11455028639180a08bc72aa41e640a18c5a0f32021c8bd014213145a2872f00862ad449480a516062c4441283e907a102860218ab512520294005872316062c42021caf1014a18441038a4308322b1c0508929156607dc01b8ac906c2010c45e8b030e42124c2f184930bd1178e5a28271098a20dc2f5843f15ee067445e86c5109e208c149822f1182178a57bc8bf163219ac3924af180162c0c5888723098a2d1424885508a571cac2954043805a04ec13c804295bb081c30845e98cae17a22a8c8a10aa114ae272852a932b04341dd4925917e2c643358924932701bc0614913884a244a4aecc970f9d064e4ae819103262aba4a9c3e101660a42238c45908e21e5215ec0cf057921de10d889082130424076471b917a143431943b387661c6a3f7cbe117d212ba38dc9930e350bde460836710ce0bdc11e823b12e91af635e898485b309ec4fb407980d601e416c81a313291af66188846894f092c2534661917a194435e4643997632f4401894915b62b745518645100a22e4321862782fe22ea257c4af15250f1e54983c7143a189a136c373005e09b2281c6610a050e663f783988c571eec4fc410b9046042c1b944e18c56254c270411b90ee06fa075c2f705fa03ac08d4a7384f60d5a356c1fb0d5910ce1f68433101d05ae0b58168871f25541c74a2580ee018c17e492b84d624aa138c12b04e1270e45d8ac70c7214da316c8251551114e45d812b15e10a8623d845310a10a36150828d0c5925962be87b30ae1233e51288be8fef22fc040805f0371024e04988b88e9711ec57b473383922742293c8c509d6149a206c27b139210342c845f1884a17c445c46f58e661d2c50e8bec8d5727240474455888a1152349c69314ed14de5688aa08a2f14dc28b83748d4b29cc45f4095804a02540b84485848e270a159c8cf090a1fdc15988c48a370ca4191851b0f761bd445f420f8402083c467433b8c360cea1e9c5ad05461aac35288fb0fad0b562c683d305a924965938b3c8677259419d405f80be01dc192416f8bbe05ba369c8c5105e1b4a323c8a112491916323864493d70b2c4f549258802224242ec8bd0cae2492019c03302e5216e27188d110ba216a3a1c8fb0e85133641084cc95f315b42b8808b14dd2bde44489cc95eb22e42a7843f02a91fd63fa85bf099d2bce23d847310ad2bc6080817700d12bbe002802100362304165835b046a277c29d88bd0772162c35d828f0756161c2d9854f02a50ed645f8081036622f423d847314bd05d62d9815282b708bc1da4041808205ec0ba4093806a05ec0ab40918122024c0ad4aed821a13a44a884a3101d24fe51a893f0fb227240a94aeb95d622ea132c2650fa52bae21b816895d322f432b85ca95cf27244f1829292a313a41f6862502d11f563ec89510fa92b9658183c88b8f17f42e34ae1836606ec02f8792959f22ec03480610f252b3611a89b48e8721d437c87430b552b164e0897c912309ac448424386da090a226c47b08992b0625881bc830b17c40c24ab19172109455888b8929f230424e894e957317dc417880e95631e743cc849d006a1f1252cc8bb02f61f1401184fa948b162c22f87f8944b04045124a4186ce00dc38b403b8a9e00ea305c0390c160552486c8bb02f6243250bc23b09b91f0e46082cb0f850f9e01a83e687cb09441f249a9847a08ec3ec45e5934a261424c85e4892b2b7456d8b2f166229943578494923723040378a5880630de43c98031123511c623888be931326240ab4999847a08ec3de87d292cb2874549491997d21d26549874917ed038e53280e2871f32cc3c18a16827322ec462810d08660e3c0408139148923b623a89188ba716cc2d28a26852f143414b4381810e1b5a07ac9a90eb21d6c4e5865906fa0e02071c66b12ca22fc0018a0906f101a645d817111da05ca02ac05501c6174c07a405d80ba01a40da46458c8a266406f4119905e205207ac11901e9148e45c812b12e10d2e2918003069527de1b8854c93a322f4434850d0ce5049604d811d024a233a4dcc247065e0c8a4d7c4b102060de24c1c8c106ba23c2167c2cf10a525b63ac89f692c3219c3fc4935877207f248ec47b11120ba451f8934922705dc07b815e861f16bc410830e91932a7c4734891905a203a0c7c18f02ce20e641688c88f3f221c4d7896110a11d26549833b0e922fd2326c7290c99134e41c87b909a5153e01c854e8ec322e407b817707b1163e47989ac8a6712dc2c742b5856a14cc45c469f849e2a62329c8b9005e023a0e2c1c5117d106620c8adb014a24a455a8ab312262b720e8c8bd117e1a7c0e84601917622e4097860088ef231423b889085a723041698760882700e420942678ca6099a32ec6510fa221d445e45218cba26e2204c52111750f261e488bc876b10243cf40a788020ed2022c045014d1e3e0228a4087d3195c1f4420982ce0822174c88705d113b627688ba8bd314c42f4441b8836274214fc78f053d192636a8648887f106c4c1439587da10fa0d4c395035224723fcc85712da214a140c2810ff10d2e1a58c4495570d6c3cd40b5816a2aaa551c01b002e037a54fc021003a037a54cc475064121de1dc88690c9e21da2e4c5eb0b912a3e45d812b11a529be10886d503650bb604382ed0d21))) (q (ReplayFast.packedGroup 6 0x63c2c741c38386088a130c57d0af6134212fc50704be07f2121c51d162106661e38c2482e72b4458241679142258202bc057118205cc2468657114221a459488530eb2100446340e79636090a02bc057118a12344e7886680af22fc13085350a0219540b3837f03320d6c46281730d7613a4105805704c219540b38199118a123426740578596123445086b70f7e163c310813f11721a5424881eb0912078424588fd105a015c45c813f059622fc105823b0be22b5c558809309ba162c2268461075616cc4be8aed13820de41b587f680af17a452f886704aa11ec43d88810a66143c26f85770afa15ec3de88fb10261f5c4d488d904f616cc47a858701ce26d44be810f000a015c0be85988a6727dc3a5810711bd133e450853284c30984462848d139e219a130c531117e23140b986bb091a195c450820b0f7e1adc45c85fd080204fc0f5849103c220b4135870b1026106c0498a5f0fc6207c433847b10f622042aa894109be22a42b785b7099e077c130455585960dc4044891c84c31f1c1304525865e12745298734899b111c33589d4888f2a2422341738d66055a096c8bf06e604b40838ae102e5129613b8a30845b09cc116416d99521e040ca8cc3196625544d28c51187a1c4454988e70b5a05b2225c8e709b1111e58d8b23164e111a20ec02f0529103e5ea86dc85bb20b416e42cd979a2fa448c8a9311922922121ca890a490846544851c831b1dac353416d883a19e20abca47117204ac35a894b0aaa1b542468b2d183a188c564800b0ace290c56e8ad1160a29643918afd179a1cbc58d85e91182291c45c817f156a20345448b23117e137c2748c5919ea22844b082cd09ca055c0bd866313aa20f4279886715e6090c5f089fb105a215c43d85610d9a1b6421f818d092212944a78ca91996207c64b8b0314c629243e686310895055e4168211129605b40b9840f021e1ad445c88a10d76203c21f899d03c2129c5368156894722e4536888e859b231435a818d89d2188c10884fb091a1b5445f84a3021a254426688b902f61a540b4894b165a23041ad85e905c622840c682cd03d6078413d858d0f26277c34780bf15d92cb6450826709ca163a536c0370a9d19f6002867c932b231423a8994929f08ec1ad82cb11421aec24881e103da28c45588aa70526229c2a746c1891a1b0228cc519090511ce0bd88c10f320bfc4a7823508e61e4a523c4910aa1044608883ab04d60d3236ecae50db91af667a8c1d1182309461f8a47134a126453689610d792cae47986be96531d6c35f4b2796062922592c82d12fd286645f80811432017404f4473917e11cc02d4b0b8d2a1272060c03701812ba6574886687bb0f6c1ee816a950722ec095879909f50be635d82f9115a162c3394a3184f620b44074875917a21d40fe83b7161619c22f2cc590bc911a656388bb0e4211a45184a65891a164a477ca6b141229944f84547988a311c41980e10f4e1e8c54144d981c613621a5c34b193914965918b10871f32ac4918525187a13d43b88c51132226941c74397988a311c4198a6b0f4e27b217cc2ff11de0be41dc83690d76151a195c49d05960caa0b2c8c506e61e541cb816504b12c8645e86570e35160e1b4835b0b052c7e5eb861a963b037c5444b178f761ce258ac8dd0bad1bb652186ed146101ce6188072962726f450e8754938711144e18ab48e432b1c39046dd8f9a1b7450eca1d17d106e6040846d039606e2518ca89116e120248ac58d15811b263ee8a3085c31dfc429819d0e9909b636488c50596230448a826d1172124424988bd016e196c41682dd84d62562136c2df0d92231448a819d05ba0b8424980b905c622f432789e1117e1d2c083826c922b0b7c16588c105c6124c429886911791b2636482cb11820b8c56988bc8d9306743a6864f117911162228aa10d92245422a452598362304655852482d705ac45d4b11960622f44f78a770cd62c6c5244b0f8976223a3a2c8b9084a1d12242c4850b3d2a0e0718a8296171b2c0ba4b09818614c42bf850e869726141a58c4c960f290c46e8468960b2a843f5820694db13c45364b0186da09bc2a644d189a2138c42b46e794921fac2eb424382f605dc121433d8f261b9c19bc793066e0cf44e04aff918221d43634afd935e23fa57dc49d10860de257bc45514911a6634c87e895e306040b8816d020600fc24e4995932a2312079c0f3035119be5e687cd0dba239c5f48a9f14122f54544866e840f081c55086c9122a2032390cadd15a21b244e18ab51019189e2408a89156a18e43138ab281431c8405045e3899226bc39189250bc52bbe26489af0e4623fc2f14aed803e2bba48ec8871239003e56e800e8dbb301436e4711980a1c423aacc050ea9248e60187108deb248c37a4ae592462fba41ec83d0de9111e59d844694ef2cec53b441988322c4252cc4191625002e20c800a814b029458849af814a2c4a264c0a500150ad615a84c88baf0ad42eb4481856a2c3a222c445090118462228610840f081c240418d95da22ea0adc18d1189004e009815a806304ac0184045808a2b9209cc087027121ce4d788ba8a431d64290410b92f6042a3faca5911710f2602283c88c1722fc044887289c3138445d45038b66182a0dbc7f5118904a623d81b6821304a408442098eb6140a0c4c1890411) (q (ReplayFast.packedGroup 6 0x195c35d820b117209a428688690f2625f427d888f03ba27440118a53144505a646088b904d21aec04888c50cae0bbc533879309f6109432583790e66049a0aec6570a62228435d820b117204ac460826907d2143443488c508ea04340ae87590eb6148420086d711b607742b489d10fea294c00283ef0b0e0fb457a415d9142231432b86bb0416230453289ad02ba1a044e8415d834a1b5a0abc8b90256230413486e28123055c04881ef1601055e45f88c10d761484312414385b60b3a048c091117e2284246855481571c1c18c4091917e061c0f0848d1142195c45f86d5118e17fc2fe8531028623041ad88c50012024406488670bd2175405587bb1362145c2b682bb05520aac2be873f0cee1f643a8831114a902ae0f788bf0daa050c46088a10cae0b2c246853106b6032443389f918b223142378c97156a24a41f483d1135e24943358b1909921c9445c817f15920244521880d15122c8c4ea846b0a2633d460e80091996055c19980650dd60bf40458a1b05120a0c584857917ea2f3453880aa82af316427a8cab17c230c44f6872d0e9e13cc3b389910f0206546288c3d0f9a2f344fd40c991820b2c32b88b9025610940918835099e113431140919182228432b82cb117204ac1f480b904260dc416c89f310ce11bc458848b091205bc3c9842f087213ec4e4803f019a03244f28aad0122088a0a1c6bb117e148432b8ad2825b0b7c171877e823b28cc0ae41098bfa0e1a04ccbd717d212ba02bc1f7006e244a004c00903de047458088c08013002426f89411142195c0ab88c70d7614c409f81851172015c1f484e90132082c23a869509f60f740bd811d11820b2c541884310ce075a04cc8a1117e12342aa406b85960dc44f2400980d602640048bcd00ae228432b8157030a231c09f81ef013204740358109192e0fa456483d114b222e40bf8ab5145e1154544863500161c8c58c8b23099a11ac45f866b118213d460e8cab09be13a461886a109e61d9c0f2848d09f605ec62c89f7100a264453887810c6206542b387fe8013228432b8157030a22e427483e9118e1aec298813f00ae082c27d817b021a05a408e88c115061a5423a894103de151416584df10ce075c03c8843035e09341e5800910460dcc0a187968013228432b8157118e04fc27481ef030a22e42a285fd001209ac246850114be1a0442e40098cae055c4a0800910ce2284298820b118e1aec09f84e907d2015c0868169030a22e40b5811d11822a0c27d84750596137c40b89c9103e2bb43c9808100f2210c341824d07961a64411812d06e5075e460835b0596277c1bc83b9000a22c4147825e835f0ed4421824d104504b64b785ca8157235431880aa821323041ad88a103c2048a035c057114214c4035820b0cae055c463813f09d20fa40868185117213ec0b58099023a2304541847504f6205c4e481e111820b2c45c8aed0f260d4c040832480d72f34450865700ae13a41f48157030a231c09f84df0132047445f806b10ce11bc64b8ac907a2296445c817f156a28bc22a8a890c6a002c3918b1916461334235866b11820b2c27a8c1d195630c435084f30ece07941a9848d09f631640bd8177132220144f2878114e2108c0ca406b924e230416588b90d76195c11d812303ae077427d8a83021205ec0bb88a7098e137446f858b00d619f41bc4123918208ec45c8425059614c435d865715da2ac4049879d114e0d9426384dd06f2162c230844d075601942d9836f06d62b1208ec6bb0cae055c45088c70bfa08744798624813304b432a88c10596195c0ab85311142061445c86bb128207bc463813f00ae0fa427488670132082c086848d09f62a0c0b48a5f035e10d42a689f7024607ac1b589c1023a288c34686810ade1504339409989d20fa402b88a10cae055c0c288c7027e22e40fb8655025a026464b8043118230740f784df02fe2b241e88a59156a332c45f8b19124a19ac0f2848d09f633d40bd817718b227dc4028a43101a2a2458189d71646292447384cd0c622f34055cbe118621a844fd84f317aa170c1c74099917200dc4608a290466026403680aa825b195446082cb0cae055c4508185117207bc463813f00ae0fa4274803704e609e4433846f0cea082c427806715060d4c3318329048e04b233ac8a109d20fa402b865702ae0614463813f117219544338037118207bc45f866388de0d7416581f703ca0d4c24684fb1506215c0bd817711560c944f2824701161e4c0378b088cab195c0ab88a10d76231c2fe821d11e618962468ad4899f230445c80371311108e6288631099d06566658cf5032a31644ab4099938e23041ae82cb117223c4263817701ee1d8433a812709f603e421184350131188e45c84250ec220c4513839d0ab10fbe462824707de167a2d2c36b0649102e47985930b4a127c33d840a8be32cc43568b2e803f008400f89f083f707540ec874683eb07d40fd87468b6f005c00c89f087470e8c1cf86128b5b195c3ac875b11e610044ce4567979a103a0b3c65702cd15564448a5e80e701cc4c2453591f61f52299c0d90f25142e45085ce89a324c41b9428591ce00745fa89ed050a142c34d8874873320a440d8398899f103c61e421f8c42189440a421d843e087435b416b89d20fb4312816a86770b4419d425f84be0dea0c7c8a1164a) (ReplayFast.packedGroup 6 0x211c2f2409790ce0ccc040838d003a14c435d820b117204bc23a810d047a0a0c39b8801100e26a43a8886f062216cc2c3837b113e054c115805b11b604942a482fa80eb05c41f6873704d60dfc2808539161e16cc01780750465023636a851680eb06a41b940638d76082c456825f03fa016c33f86d509810166462810d0cae1aec105801d05960ccc04086eb0f76210c128835b0476229c02c823b0596231419980810dd60dac1b788a104160d6c45c8475021a097c03181bf03ba06942c780c880b305c41f687370e72219c13d828f092e0a6a011c5f711720244450820b025e17f4088835b0596231400480231392107c214816f087209ec16c826b06ae1eec24682328047073429888b9025e17fc2fb85fd0222024432b88a102c6061c0118793028e08d40b28aec8047008c45c8187006a265c01780390bee073446288a10cae002404881110bfa17fc097886702c60fb464b853104160d6c1658475021a13ec02c88b9005e00d455a8929099217dc1e889af0e4605fc56481cd145e11545448635179a1cbc43386570122228435d820b11ba17fc2fe811109ea32ac618807506e2290c54384cd107a0234184849d0596231423a809708b21e5429281c90d21025e18483050596231423a810d045a0c1c0d58097037d02362c78c1d18b213cc3b389910f0206546288c3d081e2c0c1e44075917204442fb88a1156a24a426483d1135e1c8c0bf8ac9039a28bc22a8a890c6a1cbc2ff85fd06b60b2c27a8cab17c230c462c8357050e2fd43a78b030a3a13344fd89bd0ece26443c0848d0b1e06bc0ca4059835a1eec1b8804d009e01d40eb837900b21eec43386570122228410585ff0bfa0444004822f011a214c11989450801016602c837105962314046824d072608b202cc58f10ae0be417e8a530d02016446d416591e6012a046c7bb118a11d408681ab011a094418b873714de1b5c3948516811b06ac29888c508ea043428d83230daa021c467808d02c9075e43386bb06b60b2c32b8005137208d404588ad07ea15e425a41ad864e1bac126824707960f14043837906e603bc51081ad089107261dc8672835f30744354187918a228432b8009012204442fe85f70bfe22e409781cd02c60fb41ad818702f605dc3c9868f048e08d413d89eb05221eec2d0873a830f061c55a8929099217dc1e889af0e4622e40bf8ac9039a28bc22a8a890c6a008c32b8111025e219c5e6872f192e1aec27a8cab17c230c43cc86610ca21cb44f68b0316421d3c28e8c1d09e613343b389fb0f9a30f462884510f0212340ca4187956a24a426485f707a226bc39188b902fe2b240e68a2f08aa2a2431a80230cae04440978867179a1cbc64b86bb06b60b2c27a8cab17c230c43308651161e1cb44f68b0316420ee43a7851d183a0bec27984cd0ece27ec3e68c3d18a211443c0844f0329058e298820b059622e44628475021a02540b881af0f2600bc0a389b915da021c3ca858e8047195c04886bb041622e409785f70222231423a810d030e058c27d81d7118a10bc21a835b059622e4011802f02420b3c45382db048e0de409381c903f90b6e46284750646021c2ab42cf91720cb4558849d024e072409289d1126a243a0ebc091118a22e42fb812f0cae082c088823b06b60b2c14881d7114e0b3a0b1c2cb118a11d43c9816314ce26e41c5808715b2166a167c1590e8a09a42c582fe83af22e450187990bc1073632b853101221aec105811106b60b2c45c88c508ea0434004803703ae005c00e80810666210c037806b0dd609443dd836f06d60b3c20f8289013e030c0e6812513a2246a167c8a10cae17f42ff82cf066601bc41a8a3711e61ec2167c8b90a6204bc4b88333108a01bc00e88b9006e1aec2ff85fd0cae22840be825f047a0a0c39f8737100e26a43e88751062216cc44f81531432236c4e881250685075e04888a1041617dc45c812f0bfa0444462800903ae272420f842902de10e413d82d904d612ac3dd848d04650a262bf893700b90a0e13d89691016066c39c8751092d097e18082fd08b6163a119c5e90d6a096a10ec5770a220fd20b7c8c508ea04340b88025095a05e43c982470b3e05bc4f541d7917200dc048820b025e17dc088835b118a11d40868009035e0fb40eb801b0042091c11a89eb152a0a443dd89dc83af22e43c98970835f0d6c0b889530f25061e1f789a2830b2a4c423416f87ee0dbc05a416b886607bc16c40d583e60352088c8c1022214ac31280b711e505a6411874c82af294c1db4111918202444628475021a002432b88a11172044453286bb0212142c40d881f02d21d643ad85310256231c0ab86cd0db2029c045896511a20d244e84169891a17a2053c9c914de07745908a5d0a06029a0abc0890d6e1a1420a41099182143435d88a10cae21a453288b90122231423a810d001217f42fb85ff025e23cc2c782df01e6055c04483710dd21f2c476837f0211055e10581570416195c46284071336022c0d286d682af1004084826b00021bdc12887e30ff6160c3d587a902d2021c04088df06e600bc0ae89c90872055c3ec41698f961eec4d884bf034a1b5a0aec8b90a66223a0abc0250d91044645c842501220fa4460815702ba22e435d86570256082c04081690a42022c378850d10d2231423a810d02d60fbc1f6811082d7))))) (q (q (q (ReplayFast.packedGroup 6 0x272446c8aa50df229ea010c02300762284433865701222bcc35d88b9105a002455c868712fe1f8c20d881f09a6082c02788c102860d6c01088b9105a106c450897f0cae000c0bd80350ca22c3c33089990a020b1451c8646804301441c88021020205dc34a84ed017e1cdc39e87bb0f66013408088670cae2bcc044848d0aaa1052026c06307b618ac139827904a6014c0264063925a0ca4045832d066a018c130886715e620b42bc857b0a2a130c29381a5028210d421784870d321662031c7b30a62134c43386bb0cae228425185730a021b34323885b14a2138c15481410cd21df2029c05304ad014646085311172106c24e808d01160224040837913be001411a83b9051e161c53684a307ea0a443dd82bc809f12340c7403b80361aec45c8023105a02440048657114210940318075014e09ec4d58aab04760d6c14d82930a62082c01d80a700c607bc16c403b87d2048c0a3803b01560b2c00e802102021a54276804d022a013c02882c9088222cc1638151065a0dac0d68394815714ec2c5844d06b608ec165849d11e222b4147854f0b0e001453083790f76019201dc5770a0e00ea053c06300462284165853109a601d445c842500361aec004823b06b602b4053858b10c6218417984dd0a760ee450183910a9e22a40558586814f00240118063114214c41ad80ad00ea006c0918ab5125213245178445135e1c8c45c817f15722b2422a8a890c6a2f34397809104160b2c46e80a719ea20b43438c1d09ea109435d8be10cae332c6188af3139e060c2238c59107a13cc3b380c101120204521804517aa159c5f48c3d18a2269424c80c9072205dc07b84ed02b200e405f8319019e141c4f68a930d7a32a421a842f059e229a067c4a306a21452064c23b059630c424e89f1115a2a4c1d5884712ba073a060c2cb011a127408081dd036502fe29886bb0cae2284383870b0b0e20e428084a2815b08ec45088b9084a20b44d58715058a09cc13c80f10e7a0dcc385837f1071029e433802300c6117c03a86bb105a195c48783b907560d3203ac0630046228445c842500361aec32b88690a1a2994440887b00ea09ec1ad823b0a621c5c01d854b052e00e42bc857d09661dd43d58773015a12d4383851e80eb008c35d882d069a2c82031c023114222e4212801b0122195c46086c110d209a457980630e521cac38a848d0d7e2ca4171840100ea173c053820b04d21c5435d865702021e740ee80bf13a1029e1bc80811142195c20088c70d7616b408780a6817f294c0de40758a6209ec21286bb0cae001411b8a3b052e168c06780e104d61e9427f406380461aec460882d069a2c8200dc0090122008c45c80750036016403180a3105a1ca445089c9154a219c21f82cb06c209ec32b848d10a6027e35a80978c56096a00dc075004620b404880090cae22844338af30286027c0118075017e22e432b88671142006c246818e80371a1c4f189c9105a25fc2468853003605dc4b8401b86ba228432b886702861aec45c809700360cbc11a89df115a14e42d980c0812f219c45c86570f260de41ec8661161e000c28087bd012e191a05fc8a100461a1c4e4807511721d84064835d059620d405f858b0f8600c205fc65705960d7441a89c90ec21aec45c81f70062271c1978983114e02fc0ba83aa80eb008c41680910012228446081250e5201d446082690dc501d603a89c9154a1234594412580462304246818e8223008408081b514a619ca064c023091a063a051c0a305b1018e13d88a10cae219c0a188b9006e2bcc4168a95033608f426a80c9003a0204199849700c5032645c803706ce09ec0fb8702813f0204199808c812f0aa451a408d8e1a282a03ac72b06c21ca413d88a10cae219c4608a65117200dc5798a95052a08f426a809702ee1a3c24b808100ea17f4046899c812f228432b886714ca0f6425d86510cba28d431b880b0fb62022046c7db04c901d639588c1105a22841358b2b11e6141416f86c7068a018e3868b170649016613d8a40804715440888091118a11d40868657114222e4165805903de008a02cc05901020ccc421824d0d76231c324820b14de016c50c81dd10462ba401785b302a6272428540599172024446284750012018c0bd81770f2601ac02c40638122228410588b9025619241f488c508ea043400488d307da10d4217843f02d610cc02c81ef04f615340f081eb09120dac049859880b311d400d8021048e0cbc0eb87bb13d5008e32b809111421aec10588b9025e17fc2fb85fd02220d6c16588c508ea04340048023002e0074040833300d61bac3dd836f06d601644e4841f0852219c03a853104160a240bc8063138226a40e5809f05e20aca03ac17108721ca41358501011a071202cc0090222008c199809105962314421825101021bac3dd85f7117211d400b801d00d6043432b86bb0416093409785fd10ce01d40048091022217f42fb85ff117204bc011833305962314421825101021bac3dd805917c20f445648ab5039a28bc22a817f125226bc544863508ea005c00e806b150e133452188dd021a195c450820b16060f2448484c90e4611ac37a836b06de09341ad84f5199630c40be8063012e00bc0a2828b137a2f343b38bd517d22a4c3888c3d18a2032408681a90356116c1b981bf05ce0d0a064ccf50b1e) (q (ReplayFast.packedGroup 6 0x24442e8811b026d071e295840a8237021c05d8475021a208c08d81b2827f2a4c28389ec827b22e4410813f027a124c2e741c5847a08ec2d788670741061e3b38186832b048c0ca41c3822a10f20a9c3a50736054a003c6cf000d070607b89ee837f092c1db41b991be25aa0c7c18f088906be66586148123071c048404d930e23ac27a804d137506b64c78b128357146414f41a9930e1fb20d2ccab118a330c6628cbb197a20fc65783fd0695061e4c8818682df13d43b8876508a205ba0b6c78102d905ae091816a832b059421e418f8fd614da0c6cc3903f6045a007c2070fd6003a0a2c9e90289061e3ff816e830b32740a24183979a20f20bac13918722644097816f8f0226940b6c123141e05ae21e8cc302cb185408a4163989a11f20aec6ff1981056e278878282b313c465a415192aa1e0a0a2c9551969050661f8c52827330f43bb412f987a314a092c4c90e45048e67a8790822b33d438c4113930222ea046c9210119005623d86c8802700540094031806222e2088c8f70271015e09580568213285c4604101837222fa07bc2b501e7111424040db81b6070a007c00f154103c61fd8803112a112a072c009091a059a070c6a9000d037603780dd0185033e0d0838b1429032e1ad8acc81932b2415c8465165e2cc42f88a6b0d5e1d1a060c2d5158102fe2ef806a8013124400440ad8aca036c396400b80161c8c581841881572f5448c89e6814f26141538846813f26142db81848123070415840639862018a034c33700d101d654989e680c71c3c0288c3c80a730c43bb8767187a13d460d840e80a3248c50e8710809f2c6c5f08c3101ce29245ea891917d21c4461e870e809b2f345f08c45188e22942a387a317ea136201fc1f7127500f61b08a00803709cc00d403b807e13ea011c49f094d00864e48702803700dc212823114d10026004801b06da0b2c137835b13f1006e46086570036013c39582670c59006e00480910cae22844628437049e043423a859f0aa2219c45c801b02860fa4095820b15d6243427682ad125d006e0048091132a154445c88c5021a10dc23a824f0b3e195c45088c10212005c45783e902561924072820b159d005e16f82e30e2500262a888b9025622e4011882d0122002432b88a110ce2bcc010827b0e521cac26983e90a62082c028814306b6005c026801b0a02191c2008aa50b4e202440f881b0c56043c24681eb04c22be200dc03b192e008462c805109ea30c400480910046006c13d853111420d6c00b803d183a2ad45178445117205fc49489af07d22b2422a8a890c6a219c32b8af30416050c0268a87099a2f345f08a4311ba1ca439580a7008a159c61e8c51134a25545ea8be909921c8c397883d09e61d9c4c885610d7620b466580530116021c04080630f06325c618802f0a9e15dc4f68a93108e261446b8c9d19ea32d4661861509ee10f431785dd197e32bc65480f308e21342031c15d139210fc552809f0ddd014e4508009004600ec010827b0e521cac048865710ce01440a1853106b622e457983e90416005c02680a700361aec4168111093a0c9438687bb0e72014c32b80230d76008439480ab002e228432b80910d7600ec4338af300460084298820b001209ec394872b00a2050c1ad88b907d201340538111093a0c8c23183790e1a20b419287bb0e720dac1b7807517c22f34564801b145e2ad40bf8a4311ba01145ea8be9192e316427a8c31007a307449484c9088a26bc3918455151218d43978a87099a20f42798767132227ec03184d30ac2332c1bf80ad093a116c23985d9051e041c24b841d06e502b667a8a2b14be05b412a887b0fba236c4b288fb1352289203ac0911172228401d88670cae2bcc010802307d214c410580510286005c026835b0e561ca413d801b0d7620b4004849d064a1c343dd873900a62284433865715e6050c24e83230a620d6c10586bb0946118c2bb85790f7a044c339807514a6236c0da810f02b502ae0898646814f171c03a4053939223a446c8aa5092e087414c823d135228343de8587084d0136044837105b20c940658b0a807b228432b8867028614c410584d315e61aec360850d14ca21ec029818d0d4e214c3d487750f5600f403184eb0a6900f6044833f0222127200bc02300422284028835b0e5209ec433882d0006005c28385010c8e2a942d3899904c5005e01d8c970042316402884f51862008c41687290122013460e8be1156a24a4264801b145e11144d78723179a22e40bf83e91592115454486350e5e16dc3a784f30ece26442b088a10cae1aec433817b006a005c05c82d8802f2a1c26689fb0f9a30f462889a512aa1e0c521801706b6082c46e827b199605744e48aa506fe01145ea8be91526211c4c288d7193a33d465a8cc30c2a13dc21e862f0bba32fc6578ca9021a13ec012803d01e60f3c26840758daa18ac28b405181222284011803b004214c410584d30e561ca413d886700361aec41680090cae23042868a6510f6013402880751142230402886c110ce195c579808906e2044419280d106f21fdc030810f0b5a115c429407580a6152435387a906d21eac03188fb09c6236455286f90a120dec11582290731018e31589b080a715dc2bc857d0af61ef43a1405185be0b8c35f404d8a1a219c45c86571142000c0bd8035161e) (ReplayFast.packedGroup 6 0xa1431e89bd00a62f544c88be91526018c4d28a0f0f0e048c21e81150c2a330c6628cbb197a32bc44a8c9d112e261c61c8c25184e306c535876d05a20474524817b014720340358a4280f7008c2468037117e01b442a849303ee1224245835506a601ec45f806d0a1a09ec3278869004618340e6407b8262237c0a9802303ee00dc09587c502fa10940ff8057091a01ec23d85d480f72b7c470807b064901b662c83530916122445f848d092601b42ea847b0146193c3db82e312c2325c4608417199632ac4628023025602d4433827b0c9e284c4ba860705521c9c12585e6816b03ac0698cbb197a09d41e083c3077e22541fc83fb016a27640188793040610340b8406d918a028c01181f70256015c460823b084a0e2c1aa88df00da184c4c1839d07cd028e460848d0086008c45f864f0926028c4b084f50baa11ec3db82e31862325c60e8417199632ac4628be101ca2d14244848b06a6316408d886704f625d450982a90c0e108428085e682372ad44948bcd01d626bc0698925197632f441f8aa9112a060c4fd88e709e61f343b387ff132226945078787024610f408a8615198a32bc64e8987187230945498be917aa18f45818b0c81d72ad409583d1040e1034521897113e60cf2069cab5125212340218c1d118203945a289af124a2aa40c184f30182159c31e8b031619030661884f5030d028e460802303ee04ac01b84250476030420b849304f622fc1aa80a2818304c43e281ff02fa23041b3848b06aa237c03680eb133d028e011842511820d9c01b848d0c9e07dc09585d5142611ec30385590f5e179c0af83b9075a0bda04ac8c100de0ccc17e402d8c9e22245324023891a00b424987290e56272c2488023012a1eda016c493004622e4416849112b1008e246802d10d2124c45c80d30146082c24688b9005a231408d8023070a043424980c112b21ca439589cb016e18b2069c97501ea1bdc38984a1152209ac06940c1918a24cc23a83ed106e167c1f780c1033a193c48a40c1804a0d84057886908ea1fe4429885705c603043458681093e26fc47983b9037d0306060884f06ae0c5c2868157036906fe1be80bb0b35034e32d84910e4d02a648481ac805b00b443388b90b5e0e8441087d70146124c05484911172208424688c50146043410584930b9e17ac09a85f30bde034c41085cf0f6e0aa4210824b034d034e0ce865b1396163413582a9087227840128ac1048e0052054c48d10ce22e42d783a11042008c327877f0baa0aa434080a90822173a054c1bf084100b601188c50146230445c836707160e24249806711be166c0168821059611d449981c5021a02a41cf839b09ba2a5418280d283030fbc56040d38872167a051c48d117e124c05180d28277159c3e6863d003e2c72069c0230822123445c88bf0c9e124c09d88c11172008c46288bf0912122c0e280d2827716bc43388210f6e0e842e782a9084222fc32787b70496219c2ce40d392660e241c588c1059602bc3278867073e0e941d180d309ba243c2cd88df030228f444c88490939034e460813b026e0adc3094023892622e406980230cb6196424882dc8047034c41684931172008c246882110ce16bc3eb83a110a6215c15487db093e072c39584a71215034e01188b901a6219c2d783a10552124c41084910b9e17cc210824b121504f621085ce81a7124c45c813d091a1edc0ce89e108f6219c3bf88bf0416231408686e50376196432d849101a5075e3408060839f067432786d6839b124c2488ad3039a2042030c05b00c228620e6c5f30bde23ca0e5c4910926256209fc4b70f121822011c8b900461234057813f035222fc3588491129a0b8c2498a9109420b720d4c869129a124c096413f815e2c0446040238926124401180951172124c2488023105a2564394872b091a272c3db4095917220b44ac87290e56208440a85ef094e242a011c0e50922124c246813d117223142e880230396082c23a810d091612240d4813f05c61d5c3ad8759012a02dc1354095918a11d44ac897707da0254012808100c216941f541cb891a008c24980a3117d06a610588690c9e1dfc42b86810d1626fc24f83b911e602ec1be882306e624143cb86cb0b66258a09fc869118a214c54884a1033a288c2c680d2814721a43bf864f038e22e2011c8c507e632ac0728491199631642498bcd17c20d842468043015e04f4559892911722d144608c1d039213d458180a50352082c23a810d091612243f28845012a256413d80a30e521cac2558a4313960dac10387f910a6215c1ef8825161a30c4554818309e61d9c0118b1b164627bc2b38bd50ffe2fa44d284990f02048c21e81150c2a330c55e89871872309409f890a83532acc4948b03014a230427a83610392307446283f3195603942488ccb18b2124c5e68be1091a010c45c8b45117e24943278aa9030613cc43387f908de30c42ac876701be06a44ac80a31486081c586863d0ace2f543ff8be9134a12643c08123087a045430a8cc3157a261c61c8c25027e1672011c6810d16008c1db409587da20dc04a41a9814a249455489fb118a0fcc65583ed106e212c56489f10a6e1f3458687ff0c7a26945ea849917d21e045498123184a10f461c81a90229072646082cb106906e60dc837281a709ac4ac83ed106e034c258411b8276))) (q (ReplayFast.packedGroup 6 0x10b443a810f00c100c65f080e5168a01340118b03006212340028a0715a603d455a8929014a209455489fb0086060c58681f700260d8401b849310ce215c23d87f90916122410580bf003a325c0bf824317aa06b4029899100662f845f48b03009e018c4eb875280672694010802d0ac20544091843d022a18546618a0f1952043402d4021918a32ac2b2816c8027001401180af140e2b4c171894d009a008c072812b160600c42468005140e2b4c07a8ab512520294249886710ae11ec3fc8c310eb60b8c2488ccb12da122c244820b03ee24140578c59192e05fc5a28be1179a00dc0218361109e14343818357140210ac1b58a430b9e081c1d88825161a2b24554880d030627ec12181ad17aa004c09580f50e0610ac3ad876d145a09ac01080588027306c2b38013005a158434388d91636089c16685ab184a1c7c0ba40138eb625b409580f50e0610ac2e783b110ce215c23d87f91862332c5818c9704162314655810d002609ac1138a2d0b5616c411e868105460a6458d82cd184a05d44cb817b0065004e462810d041604ac40b8439002613b44db837907ee1212015ca5911fd001600288c101ca0134105802303ee04ac057890506ba0a040d081a3056e09fc1b68356800b0014460806f091a00c4433849301ca0134105802303ee04ac0578a07120a0d743fc87b710ae0b8c23d8081066602541918325047a02c43dd837106a625d4411802b0f42030c08e84e902c20a2402e853f0a7a1a040fe4013812600942158438800b3074460848d0062219c64b849301ca0134105802303ee04ac5a28c59015e281c248890506ba2c0c244848b0ff21edc42b8ccb006e010c42789f70a9a290c3dd836b15ba0294009882d0ac2222458d80210e521cac0368ab50e06081c215841f087e2c3441283df16462aa44f781830ace13cc0608ca90e3e1f7c3ea87d7135216cc2d3829912fa05dc3c985a1000a1ce437e821f0e020ddc30040139606290c56e80a5109e219c42b847b19961edc3fc8c1d118204ac0bf88c519560164394896900da2ad43818207087e2094554818309e6004c1d886210c3e096a009cadd014a081c4128aa9161a04344278c1d1182082c564880d0486159c0608cbb132e22640128823077e004a010c77900421a1a036c8210b9e1084303824b0bcd0166462810d025601b409588210972071421c805911a501b6381842b0b2210e4469879307c2032a02cc14d0525015e2b384f3018100c6072804d0416008c0fb812b120a068c0d08a0709261094018805710d22bcc00d81b90a1a208c1be862d00da02dc0b0852280af23041ae81c88063008c02b8493084a0394026820b03ee04ac4828491140e00c4569875b006e213c1b08703016e0b72018c02300ae124c212882d01ca013410581f7025624140d18491118201644ac8761006208e456b4057809a231408680e50416008c0fb812b120a068c50380af08ea006c01b884f06c2015c212810b1482226406c837d11820de4286806d918618b42e981d70b61016e02d806c817f05e406d406d80ba267a026c04d117e01b405781a8816b32bc21e8cc502c901b602680af16022302026c8bf009a123444484930ba901563ac83b0809b123402a88bf09261fc43ad864f12da124402680d31591013605f8c1b091a010c0728b45016a2ad4494806d117e015442a84930fe20b8c01e8a43040e26bc4928aa9030613cc2488ccb0046143462c8cab17c204ac0bf880d151218f44848567179a2f5402684250dc60ebc553404d992e30c409c8991179a21a45f088bf0c9e19ac58c8b030f82292416682d1184a018c61c8175134a013465d8cbd141e22543c3889711ce06aa069c4a915c502fe24688bf00aa01b424987f105c60d7450080af09561eec3b6876f0baa221443f875b0c9e25b4434802303ee00dc05f872b00b209ac49f85a7145a0c54405881f101222a433d860f0a7e19e205fc8bf091a015407284930fe20b8c036848910aa02bc255836b118a122c0118869016a04ac0fb876d006e04740bc8565168a2ad4494835d1402290c10385e3135e249455481830922332c62c875b0c9e11bc4b68cab17c22c640bf897715922034544863d121206b45e6871717aa325c5f480c10e222c0c05f403b82f600ea05fcac9156a2f84095817f15261d242db8a49101a290c03e806b0d5610e203ec12b042612b405f4055983a03945a280b5156a24a424688bf0c9e034c03688c110ce124c4b0835d0f6e0b8c5008a43040e178c4d789251552060c27980af091212ac1b5814f0922332c64b8c591956231401181f7025600dc02a80e5168a2ad449489af124a2aa460e85670c7a2c0c5864055818232ec65e8565112a0fe41018179120a25f408e807d047a03ec04a89b501fa01540e981d10445034e460806d1482008a05ac48d117e124c05a88690c9e071c42940b58926123445f864f004602d401188c100da290205ac8670f6e16bc1d082a91042193c24885cf0c0e108412585e68077084c01d406d891a124c03688bf1112175203dc13111bd01b60728b4500da123445f849300f61fc407a841704f61d6c327896d12ee0f4456488c5192e332c655802303ee04ac01b850d179a2f8452c8925155227ec45f87f101ea2ad449485e30306316442a88690c9e11bc618866b163205fc58187c1161a) (q (ReplayFast.packedGroup 6 0x3f446e86270c6a2aa441e8033183613cc4608c311956231402d83f30922332c0748033118214ac04f40e991722ad40e3817f0f1e2f540298ae50c360f1c0318c25187203a403184911996265445f836d04de231421b824f07e621a4655846f025a31640a583bb0356040c4c388a5055d03a65f08c590356075c1cb8072813f21a442980b711e5016e517861111762b240c789af024a2d145e684c5148603f446e86270c6a2aa441e8033183613cc46088691956231464b87b7002e03d42378c5911722ad40e3817f0f1e2f540298ae50c360f1c02d88bb0256316465588c5086e09bc1b688af029627e4074835f0922332c08d8cbb197a09d44cb83f9037d016e5f084911996046c4a381d6806713d4517861111762b240c789af024a2d145e684c5148603f446e86270c6a2aa441e8c3119562314019850d10d2164c4298c5903a21db43ad87590ed22f844fd84911996016c1f9809f0a5602dc1ba409f91722ad40e3817f0f1e2f540d680990ece018c0d5807314d6007c0fd81f501c62c0c0268b1b1632275c3f4868d09f21d1a02dcbcd168a28bc30888bb1592063c4d78a4301fa23743138635155227ec4348125098a20f46188cab118a325c4ba88b9156a071c0bf878f17aa06b404c876703b2018c65d8cbd107e00c41fe88e7029900ce27a8c31145e184445d8ac9031e26bc0928b45179a131452180fd11ba189c31a8aa9107a307427987671956231401984f5186228bc30888bb1592063c4d78125168a2f342628a4301fa23743138635155220f460e84f30ece32ac46281211566027c1f9849102b100ce45c8ab5038e05fc3c7840f17aa06e430d84af184a059424c803307e6124466581a918b2279a019cbcd168a28bc30888bb1592063c4d78a4301fa237431386351552307455a88b902fe1e3c20781b909ea30c409284c5107a13cc3b381c717aa186c2578c2502ca126461c82cb1956231464b8867141e11bc01984911996016c0918163087a197c08a8615198632ec65e883f07fa25244738a6b17c2093c21b826f06da052c157415999960714362835b183a23745218b45186228bc43381dd0b5e0cbc1998c5903a2037c5f0878f081e2f540dc8be90356279c48c8a9314e227b42e68b1a813f2acc0e2835b09ea30c4517861111762b240c789af024a2d145e684c5148603f446e86270c6a2aa441e8c1d09e61d9c6558c9710ce0774187832f066619143c7840f17aa06e462c81d117c22fa42488ccb018200c404f89968243231445d81e1084a12440e2835b1042077419985cf0bde056421c827b04d626ac555814f06fe04842cd830682b30744248815883c31b1443387b7061e25d415486fd04321d8c16985010bcd07764338143134d05ae0b58b1083b32d14517861111762b240c789af117205fc55a8455151218d45548a43038e23743c78c5912122f5c04c811a83af2d14517861111762b240c789af156a11545448635155230c452181c70f1e2f5c04c890900c6074e612859700610566462823b168a28bc30888bb1592063c4d7812502fe219c237807d01fa2a2431a8aa9079a060c665835b09ea1edc1718be1186232ac07a89a718b230743cc84f3151e1d9c45f8b190c7a19ac2b381b90062279c04c82d1160605620e8c8fd160106de2df883b03d207640db86a308f6228a0e6c50711f1055e45d8ac902ad072650489ee82db28bc2228b0d148627fc0b641c7917222ec0bf8ac911ba290c55a8b45145e2c0c1d9411b9862046a053c63d014d069e28081a6814b038c05241c1945e11144ff86ec837f085448641b9986213d43ff41b58d7227aa0caca2f148623742eb4159959222ec46e815282af05fc57b40b593ce00c64d281ab093200c464b805b993a056402d80330ac2048c65580b480bb055c0af8991134a283c3c3805d032906ae4d2849903532af4249805a834b1f34207801f03ea18fc07340f38c2211144d780f30c6a2aa420787cd01ca1e3a0b0cb1b145e111452189ff01e605820d1c611088a26bc5818824830f22ec024821304da04ac24584891286230c462847b09f6052c19e408d86f21274040808c82f717d42e2417584ea1594107866682d705fc0b5417185a21254232416d848618e424a8ab5038105ae581851c807704ac01d4165986213d4201416196461a4a0afc4f50ec9055e27a877082a728bc52180fd0dcd02f646081090616053a023c12b04de011c05e8544829f0d6c53c414d94d601ca098cb1b14d6029410b89f082370144060870502e9042e42f8338814b28bc52180a481fb28bc58340fb803e176a075ca49116e02c2072c01f03ea18fa06dcbe1155227ec2b387cd13de17c447340d381323092065c8bb106e17ac27040bf8ba2042a058ca2f1629029646e83fe8127327c0ac406d803200744cb405d998615840d2405b82b605aa02cc8210bd6205202bc8bb106e0904265404d979a0ffa019c1510f0e1584655403187e62632011c6111385004e60e88c10306015a002c00500261234433849301ca0134105802303ee04ac503890505021fe442b882308f6020400840058922332c0098005091a219c24980e5009a082c01181f7025631640578a07120a2b4c42b896d05c61d6c07a847b156a2f3401b8361109e1434500835714860dac1038031101a2b244bb8837076209ac4ed843f0b4e) (ReplayFast.packedGroup 6 0x26bc09284c5000e0834561884f0346275c03a8331065a2414554874f02ea1b2c4fd84f312c61f344ae80c0800f230400984910042009c1b888c50c9e219c0a189f317c2332c62c883700b211bc5e6814f081a28bc55a84450d1217ec30889af124a2aa44fd84f51862307409284c5030613cc3b3807d0032265c1ad80b914e6164440f87e30baa21fc44286db1152001c1c8827904e622e4460835b00260dc42488ccb183a32ac4628085018e0dcc07780ff00fe28bc3088ab5088a26bc4928aa902761f3422a8a8b158d01fe0608c970476166c07683f1077a076c1f1825908c2023c4be830d01f20a1c0c883831409001e3e587ad0f66158c34e84bf09de1b0c30b800680fb30744608c31195627c43e681b9160600c458680a680eb1d1c53186c30399009e0e888c08027004c01083e91179004e2498a4311ba28bc013846900262c6c5918611004626bc31a8125168a2aa42358ac701fa230427a8c1d004230c46558491199601d40e888c080eb2f8445e8183106e13cc02c8c59179a1d9c45c8ab513f61a4c0d28bd503722fa401889e701322a4c072846480af200c071804c802722f424985d510fe221446088670c9e050c3db80210db628bc3088027004626bc52188dd08d218d40928b45155211ac56384f5183a30c46558c5903a22f840c184e7106e13cc3b3805704f609dc2e487e3102e332c5e688b9156a207c4fd80f3037200c44f380750d1a1a0434584c10c521ecc46886c30c822b6c3c7801312ba172a03ac8dd148628bc58c863d17aa02645f485ed1526019654f8aba80af07441ad814f0c56015c15d8a5a804f124c013405f82fe2d140b5405b90460e02013c491199623745178a43001e2d1446084f5183a30c4655861100ca124466588c10042016c62c81d1179a22f446084f5186230745a28a2f0c222374521800f135e008445c8ab5038218d4554812508d6060c279876717c2009c095817f19562314433864f1606223407b8b110ace2f5400981b917d2325c018842513ce2a4c473805f0e8d019658d8afd15de2aa40328021106e0162032c8b9156a05fc01380e70dea13cc3b38c5903a22f842b388bd160606e40588031179a02aa02fc50700bd016e41b80588043008445d80091179008601088bc808b30c40318c25023600c461c883f152d00ee5f080a88043124c01040338be60f5a010ca2f0c2222ec564818f135e04945a28bcd098a0084327802b155220f40328c1b09e6067445f88c508ea082c08681b30066332c02d874d11ba290c58d865b0cb230c4655826b18b200ec0e388b9156a05fc095804516062f540298ae50c360f1c0318c25006230e40398987019231144528acf17c10196010819d0cb2196c327805b117e231423a88bb041604340d9803318b213d4665874d11ba28bc3088ac9031e26bc0928b45179a13140158aa9107a290c58d8c31195609ac0e88be113f600ec45c8ab5038e05fc022809916062f540d6806301921d9c0398030807716bc3938821007611fa02dc8c109ea30c4517861111762b240c789af024a2d145e684c50042193c0158aa9107a30742798767118a06743a688dd117e11d4105810d0366290c58d865b0cb232ac0198ccb00b6325c4ca826b18b200ec41088b9156a05fc022846517aa103c3f781b90169016e010819d0c9e22fc46284751176082c08681b30066332c46084f5186228bc3088ac9031e26bc0928b45179a13140158aa9107a3074279876716361d3452180fd11ba189c5918cab1606054c53b8bd5081e06e462c80c1006232ec65e89e710060fec071833a807722ec45f820b118a11d408686e5087222d40c040339176082c208811080432d14517861111762b240c789af013e22e40bf8ab508aa2a2431a8aa9118a00cc02d886908de1ba4581851d16222f345ea8ae5024a131441e8b1300a612446658c59007604ac2868c311956008464b84250ba201d40c389c517c22fa402f893d00d6239c60d87cd15260192010cb45145e184445d8ac9031e26bc04f88b902fe2ad422a8a890c6a2aa4462803300b621a423782e105c60dc4244848b160614745888bcd17aa2b9409284c5107a2c4c0298491199631642c9803b025614341098991004222ec46282e105c6124466586e901720dc462c846f007604ac655807d00d6074451f814f05b210e40bb8be1132e09cc4e4881f0b762fa408d807506921a5c549888514c5008660d840f004222ec6188cab118a265c19e811b0f0213ec0918049019a10f45f080d1022a2fa41bc861515260e4466181fb018901963ff81d280bf05dc3028126804330c4462883300fe017c03280d70ffe1bac4d283410042270406a40c5941e15743fe409f80b614ac04f407582d222fa009c8c109ea30c460e883d09e61d9c5f08cab118a2f54207801317d206e465d8cbd107e00c41fe88e700e9016e46088bb006623145a28bcd06b60b2c1b880b9092227cc16c8ccb018a230401988c501720b641ad81c500b5031645c8ab502fe04ac01d8867132e11bc035807d086a10bc21c89c901d2325c4ae823b0f3a1b2c0f981f90756031445640e9959228bc22a88bb0c22063c5448b030a3a2c444d78125098a18d45548cab18b2004a02dc8c11176084c41081dd087222d4244848b15e100ce517861111762b240c789af024a2d145e684c51486)))) (q (q (ReplayFast.packedGroup 6 0x28205ac89b103e0e9a055c8c1000e05ec05588f30eb617e424988908157001c46080ab02f6124c05340b384d6293a058c89d11022162055c48d1182124c54840a98c760f4c22e40a7888609ac52783b0814b0dd41358ab681430b445818194813f02041a2869e810b17d449583b080fb111c24a89d4800f1234003407589ea261c4158c310ace197c0dc8483120e05745078787010a01d202fcbcd00bd01d603e80750879026e52683030fa60afc3a040998c22063c01140898e422b740b94085998a06ba041ccc3035d01fe5eb8ae480fb332c54240779996048a03acccb093501ce279813880db26f43b340638eaa1d9a030ca890c69017e1e3871080bb0f1c613405b836e231202bc1a11539014e24982a080a311ac0c14045955202840c140418c8629240364035821a10dc020403383e60812014c9170655009645c893d032600d43a2400f8dee2bfa003c8bd000e059c249800e80432f8423288ef0099003e45e800e802709e4555400f801e001c00987570e26008432689ca804322e436280328027001c00787570026231425087131342067432d8021000e003c3ab886900261c4c012865b094200a2010c26b008a1244010874d1175011632d864d06ea09ac43e88830b6a139402287b50eae21a445f8a4b033a082c086812b092224040d987e30d96022c2b889650af622a447d8730808b22ec12e881911961b4447d878b12c900a613584910041009613788c5117e292c0ce88bb0416043421b812b08f2122c22986e5151e2404258809b056205f40a481470166091408f891f053900864b38976801f003c45e4015904204f2007c0070922258432c865b002a008400780b9118209bc4fb402184d625dc38488ca802b001c4b0864f001e0674462874d1175004e445864f10a1003e45e800708ce230400781d10041003e5a28a2f14862374007861100262bf45548aef117e001c60e88c1118a22ec564820b01fa189c248801511722ad40e3805f17ae2c0c37a8ae516261b7401280cf00ea053c05e831b039e2912012c8c116362b2466588c5000e23745218c1d168a32ac5178c9718b207443f78c2500ba05bc02b8664804320dc4b0865904d604fc465878d13c1007e2e888bf0416016a00ac8bf118a22ec086820b08ea001c23388c10a5600542e8801f148a067432c81cf14461b94135808712b204dc1f6802507de21ca00ac8bf1176043423a89611042067432c81cf0b9e295c37284b704d60c7409a89e10872009400a401f917e22ec10588c102120c2c189858500ea053a009c0070c9e2582006c52b016e23ca003c491000e22e441080210bd6124c2e74007892612440108013000e231401484910042004c00388c5049e003400f87f10eb21d6c1d88443095222f2014c0290fe21d6c3ac83b1088612a445e4029906e016445f806b08ea22f4286804504a2091c1268051117e083405c8865033a213c0ed81e710461c744b6837d00521d6c1d88375087e169c4ce86530ce2043c030837880a32734087803b00621bcc2214045917e022423a80b906e2219400f893915320df4099827900520b8c00b819d1396182c35286f700ee0de42a986c680771d6c54840318bea0ec4135818a804f22fc10680890b0a11d41b8874d0dd20a9200fc371117e022410685850b01004e010801307d222f2009c8bd09262d145178a4311ba003c2488ccb000e00846188cab0c2201145f088370026016462c8bcd16362bf457788b9156a2aa40b0818313f600ec5ea805300fa237401080070922124c0228013106e016445c8b45156a05845e68a2f1486003c3088afd15522bbc0c1803b00a62f545f089fb163622fc62c848b0912332c655801f11ba0084003849109260114009883700b222e45a28ab502c22f345178a43001e184457e8aa915de060c01d805317aa2f844fd89ff163622fc62c8ccb19562314105817f1606013c2eb8031123201cc028806d0182325c2e880cf00ea2aac02d401f958e009c031803100e62c0c2eb817114d60b04161801f03ea0f7c471407d983601fc0318c25006230e40398987188a311c41988a50f4e1e8c07189ed14d601f4168407f968a23745218a2f123201f658185d6804f2fa4013891880b7016c05f4075917e082c427838111bd01b665d8cbd107e03c2022c4930922008402288b90bd620842e7400f801e008a022c66d09262d1446e8a430922332c0038021186232ac5178611106e016462c81d1179a2ad460d8445038227fc4d78635024a2aa4397883d09e6004c45f8b1b02c22f540298ae5160603ac03688c508ea2f341b6826f049e19b42498cab086e2654086820b025601042cf8c97008a2a4c30d82d1157e2824565892f01660d3c4da406d958e05c430d8a9300c630940188c3900e6261c6228c47106622943d180df01490116022806d0235004e104864f095209ac0094057997632f432183fb00ad009e54980e514e1004e4b68976800f124c45e802107d2231401088c10026009c248800700d722fc044820d0b0a11d441b805906e20d6c05c88b9125a053c16c84e704a2103442788df0e7a020c05d806b05ca0b12003c64f168a00840138491106e332c5f08013183a230465588c5145e184443385d518b201642378143179a221443f837106b602e40a78a7311722ad43448591088a122424585fb103e) (q (ReplayFast.packedGroup 6 0x77c427858704e2011c36587b90f6616544f7856703722694297804d0f92012409486d2808f139c55b88e5014a15d44e588a304aa014a016c001000e00340e8882d101e187445c812b091a0b2c45f835b0416011c3dd862b0f66213c13c8273120a1b2c016801f0f92012436984db037a11ec1288107063d00b645f800d03a20b2c1ad8001000e1234023862b109e1ee45f08b45145e184455a844515fa2aa44fd84f5186226bc45c8b03008a23740b6884100c631640bf89ff009e2694297820b009a005c6548987021a1b5c2c68c39011600b202bc01f1951004601d8010808f001c55b80468053001c0bd800d04f61ca439582d904d618ac4e585b500510126003882d101e16443f1861d0c3e186440f87c90da6145407084e2808f001c4bc865b005100b62738965145e2ad42228b45000222e40bf89ff01ce2104003882d101e16443f1861f103e165428780a10aee2a0402e402990ce139c00387b710ae096c12a887b11021b4430f896511f60462000c8bb0002124c0038022804b001c011c82f00b1005e64b856102a2061405c4001800e22ec000848d09261e7c3ae875f12f2001c135817a8003009445c8017183a00b4212800d0476123424988fd0912122c0e882cb000e22fc1ad88bb105e237400088bb004a001c135817a800325e4407801300021c2c55b85fb10461d043dd8bcd00460b146548475017e015c03c808705da0c7c01483d507790096246837f002e3074016849311fa1224245800d000e22fc45c88bb105e2374023880f0bf6004c05f8ca9179a008e006823b158e002c517861100462bf45a28aa903a2014427a8c31183a27d45f082cb06b6316455a8455117222ec58d88bf000e27ec0d281b9134a12640178987187200944fb884f160600cc3f386931082045c161886d1315009660e8ab5117222ec01281610175011e563800b145e18440118afd168a2aa400681d100a213d46188c1d13ea2f841ad8c59156a22e445d88bf000e09ec16c879b004a058405f807f14fe017c05d8ca9037230e40b28035930e1264017cabd0f0e01dc21e811501061582016c48d09262b1c0058a2f0c22008c57e8b45155200340e8805109ea30c44fa8be118b22ad422a88b911762c6c0038c970ac226445e689fb034a06e44d2804d02a232a403b806b087a290c08a88dd010605840c28841130e30e405d811700ca1192012c8dd14862ad445c8ac711762c6c51781711606065200bc00711761234249803b002305ec008826b0eb225e2008c17b014d00360068007118221a43ab88871421003600688c1000e124c016400d91820044003848d10d2124c416852b12b21ca44e5800d10a5004605588bb117200940238017003e32a455a8a2f163622fc5818157168a2b2404c861115de2bf4554845502fe039c37a812b0cda001c24688fd0912122c249820b1862316460d88c1002207cc02480350ac201fc3e680730ffe269424c878100ee10f408a8083157a00bc4c34049917620cc4528193155e10c42044017956a28bc45c80ab163622ec45f8b0302ae2d1456480990c222bbc57e8aa908aa05fc07386f5004a011c1058453025619b4003848d11fa1224245849318b2306c460801103e6005c01ac1c705a209b4024852913660d640894017992e30c403f87cd00e6264400b802f9872045c5e68b1e802f158464b8c31025e26940a8804d00ee32a421e8035022a24f40a28082802322ec095836d10d2082c466890515e6005c411824900220ca44ec81b100d100964608007092620b401289590e561ca44e580b70c590096460802506c623740608007117e02cc1718759015622ec45c882d10d223f4249850d005e0dc40138a7306ae12f4407884f0f9e1f2413886cb0e3616a442689cb04421b7c16b821b04fa257a026cc970ac200e650781510171009645c88dd018210944608007117e1234059875b05c61d646188c1b145e18440558ac9013226bc0928afd168a2aa40288ab508aa22ec0bf80e70ace01cc5f08909160621a42498c590a1a158405a8bcd1082013c4d28499005e009c654878100ee10f408a8083157a00e445c8425025621a447e8489091630c462c850d000e1b2c36188cd0f3a230c012887b1102261c5318a7c807312cc01c804d0cb221dc4e5404d86e222e409584890916124c461888f15e60ba40be81790f262384561402f9862306c517861101562b2404c89af024a2bf45a28aa900a22ad422a88bb117205fc073856700e631645f08909117e2c0c0038493091a2f3402789a50932158446e80c1118202cc3ac812b10d212242458b1b0a1a290c0e380210176197c61c804d02b601dc21e811501062af40498ca90906007c0c9837d005e272c3a240c19862306c517861101562b2404c89af024a2bf45a28aa900a22ad422a88bb117205fc073856700e62f844848b03000e12342498b1b18b2230464b856113222f3402789a502a201dc21e81150106283c0c28ca9004e290c0e3804d017630e2059c0ab117622e40958007105a2304246886911fa124c28680b115a62a4408584a1119a09ac44886cb097a02f43d4850d000e02cc47d89cb0b6a086c43c40bd800e12cc10d89cb0c021c2c3018741080a08fc209404d9862261c4758c45188e229432f87a301c6013205dcbe101a502e603b80830385028658d8ab5168a) (ReplayFast.packedGroup 6 0x325c017803b005a0b8c3ac83b112ee10fc3448a8d08861cac14a803d0c5608f432c85a7133a16e45218a650fa6043c390880d005600cc00c8b4503da07ac0f28b0f076a007200ccc1b068e316461884e717c232ac554883d13f6069403989910032125c39c82f5013a170444984770c661b8429f8588803b023c34740198032007454f899701ce00e401089a4806722ec41b8067009a0112016c005117612342488c5918620044249803b118a22fc23a8015156a20dc5f0802903ee0d8405780370a1a21a40218bcd1956122c2448ac709421edc2f48903088609ac0ce8b4500620ec440b81f104a21bdc4e48201041a04740478a4303261c84406802b155220f44fd802d059600cc1a981b5064d00ce01b8361154e1a3c1758842805b306c57f89f5034a065c4c887ff134a00e42b2836b064e0c841aa80810d1d005601480110922124c0028015000a22ec2498491106e17ac28688690c1a2052009c0670025005645d85eb002900a600888b9000a02dc45d8493092217ac295862d002b196432d8442802323040e888c1006613d4618802d006e07dc60e848d0086231424584890922124c0028ac711762f8441b8011000607ec3a789f5002a193c36d80cb0ab60b2c1b0848d0922124c05780051176219c3db846f008e17ec0148353081a023c24e8329048e0de4037804e802b209c0fd8003106e2f8401b81f7183a23041b08bcd1956231405788bf00ce004c64b805918b22ad44c889290a6e00ac02685f7168a2aa44fd87cd0372269401c899701ba00d2008c02d0092001445d883717c2230401982cb09ea30c40168c1d091a010c5e68cab118a12442498ac7117e019c23a8013192e219c02c8c59156a24a402285f7168a00441c8881d107e14dc0158aa9107a27ec4fa8991007226940dc87cd034a16dc0514011800a22ec2498491091a23040168033059622fc03388c50026219c02285f7168a17ec41b8059156a316464b8b1b17c213d4618803703ee30740218bcd1956122c24480af158e014413c8273081a009c0478a4311ce2c0c390800f101a1d3c3f38825002a27d4008869300fa057c0b28c39132200e4020807480a3001445d849309221234460802d00660b2c45f8067118a004c43380450bee2d1441b8059156a316464b8b1b17c213d46188c1d00862f34655848b091202bc56389f714861c84406802b155220f44fd89f50cde26440dc89a50072190c0738b03002a010461c8074809f01c4061404d80ce000c165803703ee0d8421f868903360364534862b13a608bc128897b011e2bea024c005117620dc2ad8493091a1b6c32784e711820b2c01b81f706c21244057886700b21edc02385fb005209ec206808f02aa25c42d98049013616f40aa85b30c9e0dec3f4850713f90126460823b143e0eb44b9402989ce18ac4fb825b005209ac3d6404789ce20dc165880f0d12110c16c8096808b22ec41b805909ce00dc0fb8361087e203c344819b152a18ac11e822f12f6023c0aa8971146a1a3c146838d092e0dec17a87388027004c05f4035800607544cb80ad132500ce01988c1015e2c02019c491091a124c00288bb005f258432c865b010a110a016c8b9000a22ec2f58491092620842e740298556096c1d8402790462a6a012c0870875008660d840f1082306c46087ff025e06342ae401f986213d42cb40018922000200acb0316361f9c5f088bf117a1a4c420801480232aa40084015822e0b0416181f507be02ec08b80fb05a100462b381c901b5003e0448a58801b159c4208073022e30e40a0848f0069001e1088b10800322f4000848d000e059a004c00f1181001e000800907d222ea000c001000e123424988890ba9002e04881ba8003123400681d10002124c4b08867000e221c508875d0312272a000c007105a00040e587290e56272c24981a70029000647e84890916124c246800d03a22f845a28a2f0c220044564809915fa2aa45e689fb0016014400388bf18b213d4618800104162c6c45c8ab502fe04ac22a80e714ea2c0c42080291492013c4d284990042004c00f8ca9005e261c61c802513ee0b6442784a504e200cc365802d05a217c450488e7022e307428680070d0e20b400688670fc6207c3e7871b0cb202f43d4876b01621652010cc59001a07445a28bcd000222e40bf8be1145e18440088ac901322bf455489fb156a115445f8b03009e269461884f500160144244848b163629d4014849901ce2104249848d000e013400b8ca9130e009c0108c38805b28bc04c845501ce210445f805d14d60b04161898b07be11b40808130804b2f845178ac901322d1455a845501ce210458d88bf0043290c0e388dd00420172008c01109260092008cbcd002100a6031806d10820b0416183df13dd00465178ab5088a18444d7800d03a22d1457e800111722c0c02284f51862001c2468493002230744fa817b11fa2f8455489fb02fe20b4165835b18b22c6c46e8029097a203c3f1881f0bf200b429680a50abe1ee431587b313fe06540b682790b2a013c1688841134a06642978c39130e005c02b802e805b0004003800d03a220b4249835b117e0b2c24688fd0052203c30f861d0bf212f440f87e3145e2ad42228611135e2d1457e88b91606011427a8c31002230744fa817b15522c6c3f38c59005a009c4fb8ca900b6))) (q (ReplayFast.packedGroup 5 0x10c5f0874f183a230427a89f500ce001445d8009092231645e6882f09262b1c64b886700b2264445c8ab503ee01140248929002a17dc29b8a43168a00ac4068aa901ce159c42081b9022e269400f80168027001445d8493091a1244004800e801b019c006400f807605ec00e8055014d003645c807b1481001e460806709ea30742468005117600242488c5918622f840218361179a20bc2498ac710ce01640bd88b9156a07dc01b801514861c84007880d001608f411a822f09aa25ec0098019139200fc0478a3511ce1fcc3a7863f07d201845818b451552001c0064019905e12f4506827b04d6089431582550b0e135a009c8530cb622442b583b0801723041b08095000a22ec2498491091a00244178059117200dc0fb817b10ce0d8405780130cb6214c579800b13922b9c1488353094a17ec4b8808f057a0de200ac361015e280416c84a504f209cc55c85fb004d004e4178493112209ac48183b1097a1c2c4e487410522023c2d040119182019c0048005117620bc248849300b222e44bd8011046a001445d849309221234004882f00b222e401b81f710ce11d427380330bf2004c4e4880b011e0232009c493097a26a439487dd1396215a008c005117600241b088c1092612444178059117207dc01b8011015e025400589c915ce023c1a9891713d50046246817b09261244417805910ce214c4f080b10cb621ec3ef87dd0fc22244135874111ca0ec425e87b3033e272440f80a910e20a42005c4e7092620bc02c88b902f6219c25e88d904f609ac16c82250c5626d412a84d714c2161a004c013015e12341b080110016124c00488690efd002e17189b28013001445d80150bf222fc009802903ee0d8400880370a1a123443488c5092626843db847513961bdc1b680090f0a074427e400983a2002404f85eb0bf2272c0ce895b04de231424584890922124c00589c90e52205a00ac011092612342508491000a007445d400b852a22fc1588105011e078c00540138022004c00288bb106e1244249855b002a1d6c3ac826b0762203a00ac493091a21a43bf4013802a22fc014801110d2231400288bb0032004c010801b0bf617e42fa86e311e616cc012837f0c6e2b5c2a186fa804b22ec2fc85f511e622fc24883af00620e941d4804b07c9006e01480150032006c46284250926001445d802d0d122a9c32c88bf03ee26741d7810f0ef61b8c05f882303c60092016c48d000a22ec2498491003a0042010c011091a1244249800511761d5c250803b010a007601d84428033005455a88bf000a22ec41b802903ee0d8400880370a1a12344348043179a23142488493158e) (q (ReplayFast.packedGroup 2 0x42498003117e123400488890ba9000e00b80130006002400288bb0922124c460800d0045000e057894d000a22ec2498491091a0024007802f000e000c55185b70029001e00288bb092612342488009005e003c460800b000e08bc0088ca8802f123424980090596230424880051176003a00acc31091a) (ReplayFast.packedGroup 0 0x117a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808240400900000000000a000000008000000088020000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808240400900000000000a000000008000000088020000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808240400900000000000a000000008000000088020000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 77, 87, 91, 123, 157, 159, 204, 207, 218, 226, 229, 235, 243] 0x808240400900000000000a000000008000000088020000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
