import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21842c857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19e2444788b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b435865) (leaf 0x11161b268))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de33c5788f)) (.fork (leaf 0x16629c51883) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x19e324638c3)) (.fork (leaf 0xd619c31823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762744d88b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023846f8a1)) (.fork (leaf 0xfa1d432835) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc4d82302)) (leaf 0x1de2c45782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ba1742a84d) (leaf 0x12a824))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023f4768bd)) (.fork (leaf 0x13e2644b893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c437869) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb4561234)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xea1cc1a833)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x123896)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1a22c448889) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b235c6a859)) (.fork (leaf 0x1da1b42682d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3946a8c5)) (leaf 0x1161a7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d633c6588b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x130830))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x14227c1081f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x121812)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1021842e851) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2402803004003004)) (.fork (leaf 0x1422644b889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbd5732e4)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b635469893)) (.fork (leaf 0x1d21e434865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb215c2a853)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023c4768b1)) (.fork (leaf 0x13224444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xdb5af24a)) (leaf 0x17e2dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(bitC h 18 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722dc54839)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ae34c63857)) (.fork (leaf 0xda1ac2682d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da394568a5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a232463889)) (.fork (leaf 0xea1a432825) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xee15c1b817)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e63ac718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc8589310)) (leaf 0x2f8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe17c2d857) (leaf 0x12b826))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x4f01e)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb8569236)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xe21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xda19426845)) (.fork (leaf 0x17e27c4b81f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x2022043c871) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x124898)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822f45d89d)) (.fork (leaf 0xfa1742d855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023e47b8d9)) (.fork (leaf 0x16a2744a893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1101d9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc728e3)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1de37c678c7)) (.fork (leaf 0xd219c23827) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x620bc1682b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x122894)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c631c61883)) (.fork (leaf 0x1c619c32863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x12222408809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xea1cc32855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc157b2f4)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x10ca17) (leaf 0xee1cc33863)) (.fork (leaf 0x1822844f899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e638c69873)) (.fork (leaf 0x19623445883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdd5b3364)) (leaf 0x1ee2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b21642b819) (leaf 0x12789e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xda1ac3284d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1ca19431825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xea1541a815)) (.fork (leaf 0x17627c4d893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ea1d432835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc6d8623e)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xc217c2d81f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x139842))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb6565234)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a233c64851)) (.fork (leaf 0xf21a433865) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1be2844f88f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021fc3783f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd5da4246)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc35867) (leaf 0x11862926c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ba36c6a8d3)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be344678c7)) (.fork (leaf 0xde1a433863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xea1941a825)) (.fork (leaf 0x17a2844e88d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021e42c839) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xce595242)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd619c32863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11620c05803)) (.fork (leaf 0x1722644a889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xbf57723a)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61b435863) (leaf 0x10d613424))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf61cc2d853)) (.fork (leaf 0x14227c4e891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19226444809) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdc5b1360)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722d454839)) (.fork (leaf 0x1b617c2d84b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14224446889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1b43282d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de3ac578ab)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca19422825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xca58d240)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x6a054)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1e61cc31833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xba56d236)) (leaf 0x1622b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a432849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xee19c2b847)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de33c5786f)) (.fork (leaf 0x18622c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd95ab248)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1742d81d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2744c895) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be36c6589b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb255d2b8)) (leaf 0x15e2b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de37c6784f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1318b2))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2744681d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x140850))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd1d9c336)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619431843) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf21d432855) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xc357f23c)) (leaf 0x1622bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023f44087d)) (.fork (leaf 0x14227448821) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2744688b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdf5b736c)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf21642b819) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19e27c4888f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21b43582d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x17e2dc4f897)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe619c31823) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023846c8a1)) (.fork (leaf 0xea1942a835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11f88e)) (leaf 0x17e2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfa1742681d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ae2644b893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c437831) (leaf 0x11f637270))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb5563234)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xf61cc1d833)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd4da2246)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a625c49883) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23646a859)) (.fork (leaf 0xe21bc3384f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1be36c678cb)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d636c6588b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xda19416825)) (.fork (leaf 0x17a2744d81d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1021e43a869) (leaf 0x13f84e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xcd593242)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023045f8b1)) (.fork (leaf 0x1021842c821) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22644b889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c237c6789f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11d80a)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xbe16c2b853)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee3d479873)) (.fork (leaf 0x19224444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xdbdb035e)) (leaf 0x16e2cc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45b839)) (.fork (leaf 0x1b61742d81b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16224447889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee35c63857)) (.fork (leaf 0xe21b43282d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1622bc568ab)) (.fork (leaf 0x15e2a4538a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b232462889)) (.fork (leaf 0xea1b432825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e63ac71863)) (.fork (leaf 0xee1cc2b837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x120890)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xbe16c2781f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x5b036)) (.fork (leaf 0x16e27c4b817) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec39863) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xb956b236)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21a433849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbe15c27847)) (.fork (leaf 0x1be27c4781f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac678af)) (.fork (leaf 0x12622c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd85a9248)) (leaf 0x1722dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfa1742d84d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb155b2b4)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1be33c6384f)) (.fork (leaf 0xce18c23827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2744a81d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd159b244)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd619431843) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x15222414809)) (.fork (leaf 0x13e2744d88b) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ea1d439865) (leaf 0x13c848))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11e88c)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023c440871)) (.fork (leaf 0x1822844e899) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdedb624c)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1b43584d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1151c7)) (.fork (leaf 0xda1a432845) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xbe15c0f817)) (.fork (leaf 0x17627c4d88b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc33857) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc758730c)) (leaf 0x3b8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822fc5789f)) (.fork (leaf 0xc217c2b81f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x7)) (.fork (leaf 0x16e27c4b893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11b806)) (leaf 0x1d62bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e234467851)) (.fork (leaf 0xd219c32829) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x20230440841)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x2022043f879) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd65a5348)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 6 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc21742d81d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x16a2644a893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac3382f) (leaf 0x13783e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1de33c6584f)) (.fork (leaf 0xde1a433847) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xde19c17827)) (.fork (leaf 0x1ba2f45089d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d638c5586b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xcf597242)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c631461883)) (.fork (leaf 0xce19431843) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x14620c11803)) (.fork (leaf 0x1b22844c889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1d439865) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc05792f0)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61b43582b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x10613f) (leaf 0xd219c32863)) (.fork (leaf 0x1c22844f89d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x11e23445883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdcdb2362)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1b617c2d81b) (leaf 0x128820))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16228448889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1b43284d) (leaf 0x13683c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d636c678cb)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf616c1d81b)) (.fork (leaf 0x1422744d88d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xcb58f240)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x10aa13) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2102202402803004)) (.fork (leaf 0x117197) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x125643274))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbc5712e0)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21a432849) (leaf 0x133836))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xda1ac2684b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023c4778d1)) (.fork (leaf 0x18624c41803) (leaf 0x13f677282))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12581a)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2d45689d)) (.fork (leaf 0xfa1742a84d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b634c4d85b)) (.fork (leaf 0x10c16f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb355f2bc)) (leaf 0x1d62b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x720dc1a833)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf61cc3583b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd2d9e33a)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe61ac33863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xda1341680d)) (.fork (leaf 0x1762744d893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21d42a835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xc3d802fe)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61ac2582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1c22844e821) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2744888d) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdfdb836e)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b21642b849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ba3544e895)) (.fork (leaf 0x1c62cc51883) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe619c31843) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62744d88b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023846e8d1)) (.fork (leaf 0xfa1d42a835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11f80e)) (leaf 0x15e29c4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfa1742a81d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2644b893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c437851) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb4d62234)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x104a07) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd45a1246)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1b616c2981b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16625c49883) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc35867) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1be35c678c7)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d636c658c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x7a0d416825)) (.fork (leaf 0x13a26c4681d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x106a0b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x121892)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x118a2f)) (.fork (leaf 0x1021842c851) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x640a813024043084)) (.fork (leaf 0x1722644b889) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbdd742e6)) (leaf 0x1da2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b635469853)) (.fork (leaf 0x1d21a432849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xea1cc2a853)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15224444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xdbdb024a)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14224447889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21b43284d) (leaf 0x114621440))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ca2b452825) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1a432825) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x4207c0e81b)) (.fork (leaf 0x17627c4d81b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e63ac718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x120810)) (leaf 0x3b85f0b015e2a85308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xbe16c2b81f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61dc39853) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb8d6a236)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x10e1d1)) (.fork (leaf 0xe21a433829) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xea1942a845)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x2022043c861) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd7da8248)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xba16c2a81d) (leaf 0x129822))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1aa2744a893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1be3746d85b)) (.fork (leaf 0xde1ac2782f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb0d5a2b2)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1be33c6388f)) (.fork (leaf 0xee1bc33863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2744a88d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd0d9a244)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c634c61883)) (.fork (leaf 0xe61ac32863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1322240c809)) (.fork (leaf 0x13e2744d893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c6789f)) (.fork (leaf 0xea1cc32835) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11e80c)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x134838))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf61cc35863)) (.fork (leaf 0x1c22844f899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e638c59873)) (.fork (leaf 0x13623c45883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12681c)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xf21642a819) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19e27c4788b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235c63857)) (.fork (leaf 0xda1ac3282d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x10d1c7)) (.fork (leaf 0xea1b434865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b627c4d893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc758723e)) (leaf 0x3b85f0b015e2a84702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc217c2b84f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x85)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61d439853) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb6d66234)) (leaf 0x1d62ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c234467851)) (.fork (leaf 0xd219c32849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17e2844f81f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1da3945686d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd5da4346)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 6 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1762cc5583b)) (.fork (leaf 0xc21742d84d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13a2644a893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23646a859)) (.fork (leaf 0xde1ac3384f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1be3446788f)) (.fork (leaf 0xee1bc34867) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d638c6586b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xced96242)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19631461883)) (.fork (leaf 0xe619c32863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12620c09803)) (.fork (leaf 0x1722844c889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21d439835) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbfd782ee)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x20238440861)) (.fork (leaf 0x1822844f89d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1922a444809) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdcdb224a)) (leaf 0x1ee2fc5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1722d44c839)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16224446889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xda1942682d) (leaf 0x115623444))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x16e2bc53827) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d633c658c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744d895) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xee19c2b837) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xcad8e240)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x79072)) (.fork (leaf 0x114197) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61cc29833) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbbd702de)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21c434865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xa213c2684b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x114a27)) (.fork (leaf 0x14624c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd9dac248)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822f45689d)) (.fork (leaf 0xc21742681d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b634c6585b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x138840))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb2d5e2ba)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be33c4784f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105603262))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf61cc3585b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd259d338)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0xe619431823) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e2744d81b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x116a2b)) (.fork (leaf 0xf21d432835) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc357f2fc)) (leaf 0x1de2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61ec3584b) (leaf 0x110619430))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822844e821) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13a2344580d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdfdb824c)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b21e42c857) (leaf 0x12781e))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1b435865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1be35c4f897)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19e31c61847)) (.fork (leaf 0x1c61cc33863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62744d81b) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ea1d432855) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc658523e)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc217c2d857) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e27c4c897) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb5d64234)) (leaf 0x1d62bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21a433865) (leaf 0x10760740c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c4d897) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021fc3785f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xd55a3246)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 6 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b616c2581b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16626c49883) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc3382f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1de3ac678cb)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x15a29416825)) (.fork (leaf 0x1ba2844e895) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1021e434839) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xcdd94242)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023045e8b1)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1422644a889) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b846))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11d88a)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e635469893)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xee1cc2b853)) (.fork (leaf 0x14227c4e899) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15226444809) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdc5b124a)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822e45a899)) (.fork (leaf 0x1b617c2d853) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a224447889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfa1b43284d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3ac568ab)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1b432825) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da39471865)) (.fork (leaf 0xfe1dc33857) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc9d8c240)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xbe15c2781f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x6604c)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61ec39853) (leaf 0x13a844))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb9d6c236)) (leaf 0x1da2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21a433829) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xde19c27847)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14622c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd8daa248)) (leaf 0x1722dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xba16c2681d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x2023e4748d9)) (.fork (leaf 0x16a2744c895) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be36c6985b)) (.fork (leaf 0xde19c2782f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb1d5c2b6)) (leaf 0x1d62bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de37c6788f)) (.fork (leaf 0xde19c23827) (leaf 0x131832))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd1d9c244)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619431823) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x19222424809)) (.fork (leaf 0x17627c4e89b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xea1cc2a835) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xc2d7e23c)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61ec35863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023e440879)) (.fork (leaf 0x1422744c821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13a2444688b) (leaf 0x144681286))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdf5b724c)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822e45b839)) (.fork (leaf 0x105159) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b43582d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1181c7)) (.fork (leaf 0xea1a432845) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4d88b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc2b837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc7d8830e)) (leaf 0x3b85f0b015e2a85302e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xbe16c2b84f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x87)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c23746d89d)) (.fork (leaf 0xea1cc29833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb7d68236)) (leaf 0x1d62bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21a433865) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba15426845)) (.fork (leaf 0x17e27c4d81f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23bc678af)) (.fork (leaf 0x2022043e879) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x124818)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 6 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xba16c2a84d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1181f7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1de1bc35867) (leaf 0x1378be))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da3ac728e3)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1a433827) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2844e81d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d632c5586b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x122814)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a631c61883)) (.fork (leaf 0xce19431823) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x18620c21803)) (.fork (leaf 0x1b22e44c889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1d439855) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc0d7a2f2)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61bc35863) (leaf 0x10e615266))) (.fork (.fork (leaf 0x10b13f) (leaf 0xea1cc32863)) (.fork (leaf 0x14227c4e821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13623445883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdd5b324a)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1b616c2984b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ea3545a875)) (.fork (leaf 0x1a228448889) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1b42682d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1131a7) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b633c6588b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1422741081d)) (.fork (leaf 0x1422744d81d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1da39462865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xcbd9031e)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1021842f851) (leaf 0x12c828))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x610a212422843084)) (.fork (leaf 0x13225c4a889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x125643484))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbcd722e2)) (leaf 0x1da2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a432829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1a233c2884f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023c4768d1)) (.fork (leaf 0x18628c41803) (leaf 0x142854))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12589a)) (leaf 0x1ee2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba1542681d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1aa2744a815) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c43786d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11a804)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x398370680ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x123816)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x10f1c5)) (.fork (leaf 0xd619c31843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62744d893) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1d432855) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc4581300)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1c629451883) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2744680d) (leaf 0x145683504))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe05b924c)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31aa2eac41f18d1174e20f8c668ba3107c63245cf883e318a21ec43d18b9173621e8c5a8b9310f462c45c7887a315a2d4c43d18a9110e2218c3e8b4f110c61e45a5888630ea2ccc4431871163e2218c368b0f002c617458389222f622bfc49117ad15f62488bd48af312445e9456f84ea2eda231c463174d154e2318ba488cb11945cc449788ca2e5a220cb89092e11045bd4549892e2dda2a2ca4f1111150e525887c8a83293c38e453f949e1962059ca4d0165016652680588a6b250459289448a67284431e87d28a4f29440568457021514964758967127d147e3c88b010f1d144e1db83d08a1f1e5438687728a0b0f7c31a88e10c5113a60878a50892b35240008d4a805b2944085802d022112364c8899307a506b60d6877480c3295c1b6806106e91186529877315fa1dc222fcbaf176218fa058c65501622952221cc3307c230d221ecc5118a6059638d816514a910ce6208aa7188510c66368c6f031b063439c8a52883f317c1fc8c60820b307c60e8a9f17e5040660381011811002e0058c19180e3024140800b0896124460c810517922f645f5800b092209d460c810518362ffc6008bf317ce2f5c2748bc685032f7454d8bde820b30246038bbf151e2f02005c505020a12445ed844b179a12345de8463175a0a042188433087a110c20f800b1e3a3c6c59e400b80162d2a20fc41f16b1110e22f8b62887b110c5b84433887a2e02218c43117210a062308b9e820b1244225827508c611945f78bf117ba2f7c5ec8bc917962efc5e08bb9174e2e64082844108662de45bd8b7516d20a045b3410597122e0c5c2810509291416248844b04ea300c6028bf309b22fac5ec8bcb09d32edc5d78a87176113665f98bdd152e2f7a24bc49716ca0f745b3449788662da224ac6cd14a112465e783f517a1112e13a848d177509d62488495089611042198b8b171a2e145bc8b7b16ea2da413a8b66892b11945cd449188c62ea2246c48d08ca11845ce448d88c62eaa232cb9300062e52231cba107be2e8a230c43108962e3a218c43d08622dfa21ec443087a2dba221c45f08862d8222fc45f08c23c6c78c8b3a88c3002c5a4445f883e2d5a225c43108822df2218c43d08622db221ec443087a2d7a221c44308963c6478b8b388897002c5a34443883e2d52220c43108662daa218c43d08622d7221ec43d08823c5c78a8b368883002c5a2443d883e2d4a219c43116b610cc21e8f131e222cca21ec00b168110ce20f8b4e886310c42198f151e262cd2219c00b168510c65a8841f949a2d32005ca49167d00260048afb001510760048af90015105e0048af7001510560048af50015102e0048aeb0015001e0048acd001500160028a77000d0fe60028a75000d0fd60028a73000d000e0028a71000d00060008a6f00050f860008a6d00050f7e0008a6b00050f760008a6900050f5e5278a4b14c50f565268a4914c10f4e5258a4f14bd0f465248a4d14b90f3e522800a879b290400543cb947e002a1e2ca3700150ec6519800a875f28c400543a793c2002a1c4c9df00150e1e4ee800a86ef261400543699306002a1b0c98100150d764bf800a8687225c0034341912a001a19fc893000d0cf64488006867721cc001433990e2000a19bc86d00050cd643580028667219400543318e5a001a18fc72b000d0c76393800686271c9400343118e46001a184c70300050c1e3808002860b1bfc00143038cda001a180c667000d0bfe332800685fb198c00342f98cc2001a17bc65f000d0bd6313800285e7188c00142e38c42001a16ec61f000d0b4630e80068593186c00342c18c32001a14cc617000d0a5630a80068513184c00342858be6000a141c5f100050a062f7800284eb17b40014273800e17ac0024271800e17a4002426f800e179c0024253800e1794002424d800e178c002424b800e1784002423b8006177c000423980061774000422b8006176c000421b8006176400041e18006175c00041df8006175400041dd8012174400541db8012173c00541d78012173400541cf8b9200220d4c5c70011064e2d3800882f3169400441778a8a00220bac543001105ce2a0800882e314fc004416f88ca00220b6c461001105ae22f800882d30d040024167867e00120abc33d0009054e19d800482770ce40024139866e001209bc335000904d6184800082130c1c000410786020002081c2ff000103ee17b800881f30bd400440f785e60022079c179000903260bb8004818f05d400240c582e60012061c171000903060b78004817f05ac00240bd82d2001205dc13b000102e609c8000816f04dc000409d826a000204cc0c90009025e063800481270314002408981860012040c0c1000901fe05f800480fb02f4002407b8176001203cc0b9000901de05b800480eb0204000407180fe0002037c07d000101b603d800080d701e4000406980ea0002033c07100090196037800480c701b4002406180d6001202fc0690009015e0338004809f0194002404980c60012016c061000900ae02f8004805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x29e41b84959938a278242fc0eb0b7e0ac23a9c161109e29523a8ca0b140a299a3a1c9d5112226c2363c3190b0a1272309c61314b51a6e18a84cb094117d652a80ad0b0f166c12b457f83160ae415642e78e7a1d0c1e942df85be0b9c52a885f14a115be15f82a689b3085410983d086770cec52d449183160a9a225c7510ea60f4a221c4730a12127221ec53712b110ce1ee85f4883f1d343a383d2817702ec09a83d084eb238446e83d2820329442748a8d022903fe4a18b29127d002e2198a49083e10f42318c4f088615fc2b7800b04ea112c2488c2f183a30c45ee84d901fe2f7c60f869b176103fe5db8bcb02022f7c5ee8c1f183a2efc5e080ff0d8e2942080cbd9178e2f5c5f68bff020230522b7c56f17ce161c0828bfa8aff161c082857f17fe305c0058c30949310c463c4433991a322c5248c7b086631f2524c463189617342ea85a7886231da231c5a7149215f460b84630afe3002524cc2d0afa30446038c091856307c5508c1c8afb118c5fe8bfb09b211962208be288c711042b78be8888315f45248a4b08c6119452284409497117c5da4a4994262f12522cb830c222e12520cd3b000e34f251fcd75000a35da51dcd83114e361251bca3714a2391422d8e42946f390c4bc8e448fdb3ad428e8eb68aeb1fb476f85751db91fb63f68a5a946b3bfc20e8f008b073c1c0048f088aff15bc5f685831426112c5e4456f8afe28d422f856e946b284c5e34a339ad20cbc6b3425784ae2952518c66307a6226449f4a1f88d2189a50aca5b0dae198c4fa4a13977e02bc5e04a01983a307c37c86f707ad023e047808293e70f5c1fa83d493d717f43ba49e580020d34187830a93c326e459389b28c6f18dc3e944db9d2a136c74b49b7930e27144db497b8cea17e42fa488d91ce18cc31447218e4225ec446439b8736295a4efc78b06220b8c1eb48fb91f62cac48142ff94a20bfc18186da86231e1c188878a93bb0e741c983d4939f215c38c878690e329542cd88711397295443780a507a921c652a815b10e1268e7048e0b125526163c3878b02ca0c442a0498383de06ba4c0ca5b13ea2cac4fd45138766144a130c26114a925fe03b807b048525f64d98b191375158e2b18a5a92df214c36c496387ce04dc1f64959865a12e249dc98913160f4a3b7c76f14a524de52886dd05f2248e37483d68a07295c132826704d60f541c7850314c924460fa81f707a1031652b837500c2129424e8167018a0f52469ca89048d234613381490491231e2f783d5007603f244bc207033a170416d82a4912b058412b450394ae140c1c88374912707dc0414891913622841e9488f8a1611d424e488b899613341ea488981ae036c1e8487d92022c8448142f994a21b7417c86d890e70a9c1588acb105921c6133825e90df095c12e80bf10db09a41ea486b924e24b41eb447188e226c228ec51d14ad19b60a5866c90cf13340a584a090cb13340a584a28a87295c1a088fd0636150a42dc2e102fe186a2a7c761036a2acc0d7454b8a9e152c15240e594a202a4072811090370c94265881989862ab425e472387461c8a401c96112d6299a37ec32508060fa237dc6fb0dfa299a3fec6330d791fee05e83d48cc723d433140318062295a3fbc67f11ea25023f6cedd1dbe284a3c9c52b0f251ec63c78aff0f191ebe6538cbc8f5b33cc1368cf48f4f25b44a54793865a0e0a089c11314a11e463358a5a8de3288c37844e189c229923c1cec7082a3b223c0cac3054d1dfe52882db02290ff670483fd1c151df608a8a508ef7215c42d84e8821f0e8c2b040b194a22a2c08740af815e02c452847799bba37c23b8ce510816394a3b5c9d513791cb6774872c8e7311f42ae47038e063bca396c7031de119ae235866a8677159c560855c860b0cec182472b85522afc15247298e8226e2393c9790c1e1bfa392c6730c511c8e2b885608e3b07e42b1466b94b6164c335471b93aa26d238ac7970f1d1c4e39b89d513691c463cb879b14cd140620a85008a8f3a542678e968a03140426385230a8d1c0e77684171ddd1bfe37f8a508de7294430786f28e031f443e783d28d9323c436446ff8db22c2c36d46f394a2214c33b86d88de3289c53346d78f9a1f2c1e946d38cfe1af2368c20b05491b3639b89bc8d9323bc1e946b98cf225b44a146ad83fe0a9a353c787162a1e22343c7570a3d0c1618283d28ce328845128a668cdf221445e466d89422b4c251466b94b607e42b985648cd323d43e6867f0c51199e25f8ad90981199647589671291198e47983d28cc31f2452d45ab882e16aa32fc2e1055d19662b08a5a8cab0d2c1a283d08c4f127425280c509960f522f8c3570be114be296852f0f0d18961f087c10e0e1c12311ca5b0f82188650889f68c3f0aec0ff82aa8c3b07cc157461b855e2b14154461987f60fdc1ea461788d615a230ac47d0c27164c2ae45f3923a17ca1e1c951129a299a1e0c3c107860f422fdc341120217ce48f83d68be30d3c1e845ef8232046c1ea45ed8156095a2f5cac70fa517a650f8a110ac9179e2ca855c8bcb15742f1c3bd07760f422f0ca5504c22abc12e459f82ca1fd4053859f04ad0d0647e834112010ea61d683a907a10e161c2838b07a9177e7878f1e892b12546aa45dd892a354a2edc4951aa1176624a8d4e8baf12546a6441f883e) (ReplayFast.packedGroup 6 0x39fa59bce2f0bb92cd67028e1c9667381c70d4b2b9c0a386a594cddd1be52c9e6da8dca964336dc6e54b1b9b6a373258ccdb71b992c562e98da0892b346424a4b0f9a361252584ccf11a092c1e6778d04960333c46834aff998a336257dccc719b5002e0058cb495f3002c6594af7981a163a220caf708822f9257bcbe117f1160e77b85828bab3bd42c145cd9dee3bea2d3cef51df5035606a8c9c8a93035464d400b81aa002c64f44638a92321206acaf70b4e17542e680d508c6313257bc54919112bd62a48c868b073be42c147039dd61c0a2bacedb0ae92bce76c857494e73b5c5394aeb9daa29ca3c1ceb30f052b8e758878292f33abc4bc4add9d5a25e2390ceab0e412b6e754872095ab39c451bcad31cc5177672085dc8bb738fc2ed47719c7a1dc451b8e4a8ee31dc472c4ad3959e2b4c71b8a371c8d2b4e3b88e54959f3884566ce0d159737dc563cde31587374c560cdbd14b3369c51fca331b25174e6b285d28ba3358c2e845c99ac2172251dcd5d0b8d28ce2eb8a3b147e356c5198d6a947f28fc6bc4a3b9476361a24acd2b0929166669485988af3349c2bc4a419a46154a2ebcaad0bae29046908a591a6129065208d3e955b342c553ccf715473384522cccb146b32ec509cca50b9f32442d4c43118fd163e6118496886325ec21885cf0b523114610858e886310c4638497b98161fb65f08bf488bf2dd422f45df96e6117a2c1c5df0b0628d478245838b063c322efc5df0fda28d478147ed8b063c2a3c1c7831d8a1fb475e47838f063b3a4bcc9791d861fb475d49798f063b32390c7211d821fb475c47218f063b2a2eec5dd146e393a2eec7711cb9176e2ed8a371c99176e3b88e5a8bb3176451b8e488bb31dc472b45d38ba617645198d728bb328fc6c045d39476363a2e8c5d10ba628cc6b845d3947e35fa2e8ca3b1b1917262e485d1146635ba2e8ca3f1af9172651d8d8a8b8f171c2e48a331ad9172651f8d7a8b8f28ec6c44495892a171c52c8d388b8f29046a345998bba166452c8d368b3329046a245798bb615e452c8d348af329046a145538bb2154c52c8d328aa729046a045498a92174c06a8c490b9115262188c74892f125c2e885c70b32311a24bc43118e5117e2bc8a1308be154c24b85491489116e4bc845b14a1140e13485028a8b0b9c44883d30c1625ea2a0c165065e1504390854490df21bc52a45e594b616442f24aa194b616542f24a9f8572053c1234a4b9c12382c4d18a4a8c5f062c2b7462987be18bc31449eb87be022c041413d87c211bc0a2813c91a7294c3cc89ea91a30f7c06680a7010522361ef888c8e47099c0a488d311a1159e52d83a30ae21c8c562856695371c8c52d4a2b945229545158894952f0f744bd498394a600f44c14a8d87be02ac041489387be224a336c4cd0cd90c2e000830f08da0c2a523c3e10322057c09e4a398012291a393c3df0e4919a63938a508bcf0f7c334450f8a1e294a1acc35106b21492175c2df05d50efe52d83bf0bcd275e15d861c8c2b185452d43ef87da2b641f7408f81c20f7c05483a503fa023a08aca5100c6012408a43eb87e22a341f545c58d7e2c0c362450d92822c3c4a4441d854e2ad415541b5886a107428685af0b8905ee1fc84cd02b207440a5817a8367294c0d98aa3036925de430800913ae25dc523456194b6159c5628560816302c408940cb87ea032a2b2c56514b515762ae8a5a93c7159c52d4801900229523ffc7ff14a921a600388688eeb1dd45294875800221d220ac41513c5105e20b8a38951f10742e240b3815e02ca527c0010615195e0578a4f0cad14fe057853e95130f8409e44678816119a397c3f90e5d29ee1ef808286db0db452b4a7187ba00ba1b5c36b14ad290e1fc817a837306e452949fd8366294a039c00300e506be0d78a5293f706d452941b7836e294a382c3e10e09096e12d8a5484bb097452a425984b2295217dc00705f5097e12f8a5486eb0dd452b437386e6295a1b7c36f14ad1dce3b98a528edb1db452949f9883a290a4fbc9fb14b527d64fa8a5a8dc727f452d46e193f2296a36fc9f714b504360868a508217042c528455f8abe296a36ec6df14a11b6e1ef86288db31b8c52845a58db229422bec6e114a1135636d8a5089a31b74528446589a2135453240418082295a06ac5a501aa309c0828c1d183e30a43778a51181230345fb846517ba03b45ef428197ba1a545ef40d594e215f46048c07050215f46038a7101aa11945fc8be10af2284c22f8553092e29142a48b7314f62dd2140cbf317ee0a0423240d597ba03545ef4a8783e62a1616d82b0836306c45294a8392a61a1429a4a7981d2038c1e84a7794a20ba4028810a94eb32843ce8ca288ef11dc1e845cb801216dc2e5411182222942522ca45170d15f62be8c108aeb15d47714a738aea3b82538c57d1825117e22f8bb29427284c5e14a6f830e063c2894a6d94ae00f4033836e94d709a41338a5707aa0c54281837486ab0d441aa89d5136129a652a80ad05d2095a531c245155209221c6cdb9071a36ea406ccf3101a33d2530ce091242382a407ccf3101e33d252fc02d07a904ee52b836d02760dba52ec7ab03de0f5c00283d494b334bc16f8d2c949b34046818cf319ea339c5648cde9497249453347f98ff229521b8c37114ad292652b8a0b86ea))) (q (q (ReplayFast.packedGroup 6 0x30ec0054c478a92002a622c1d918f5310e72f84871cc1310662081511885177e4ea8ebe88bf311422f85ff0bbd31165298a570bbe010c22f4c3f9c6a257c7194c3d9dfa160a61dc46301a930e6345864d0db52eae06882e1175530de0c58c358a5613fa619c96d181930c653a8c7c985f0cb429584b8985b294c019850b1857053c0d84c298e2e1e8c3c745398a7214b44da4c27832e06644d94c25888e10a25cac0d11729308e1e9841f18431a3c304843287ef0c941fb83ea98370cb422783f098331a2c34783d2982f261c4ff4c1593aa22f2609c03314e10a5614a82d109a91ffe52d8a290dc11bb652a86470ffd1bae37586ed14cd304618d8c0f8c7a23f2581cb0312090d0e1a1833f11fd181652883d70c0a24da606c9d50c1e107c39f40478062011c5384c0b8a5a13fa393c64d0e4d30164d689f49807065c600c2e10e552ffe4ea860f11792ff61948a4e97f700dc538465394a2194c37f478986261e2217fc88b0ccd021604f808485ef0bdc17f4bf9857e062c1544bf78972130419280c981920f525fac7950e2e147a5f8c1650a3d2fbe2c9856897db029c0414b9b85b22e6a5f5c35114ad2ede5128bb697d31e541eb47978f2e1e2a5f3c88b09412f962a38e9e97c70d4c1a68bb090ef21dc43a42f786020bdc26a4be19d123a6a24bc159099a199a220ccf3102233d2082c441020a125a5edc353069a2eb25eccd991b592f5e3868533907a14ca5eac9ad0dbd076665081d919452f4e70484091c152f465cc876e95af12f456b84c0979f29445e6c0ad02152f2e24686de9793169c2ea4bc799421eac6514bc58b3a16443704bc3999233425e0c14f04812efe2b98568977b18342464bbb85c20aa2409ccf3102633d2435ce0910d6382a5dcc14f09452ede4e88a38976b0cac25c4bb385a60b945cb4bb1840e08241e84baf85a60aa25d6c1fb03fa0f42591c8c11646230a5d5c2bf02fe0aa25d4cca10f46328a5d3cd57063635625cbc4c9172d0ade16182b714c9202e402880a974b183c52842ff85fe24025d1c32b10312e8652882e10215202e4058a66973f380470b4085810a29ea5cec25304960a644ef4b9b832e0a92462c2db0da105ce0b98a649107220c4624b999382271c5334b97898e29925cac2bf10b5202640483d697270b6c5284b918e621cd41e94b8f99a2339a5c5cb8b16462e3630389d511852e2e30389d511811ffe40487fe971329444b98a510ca6183c2d24b878c621b6a559c2a515660aaa36eca510dce192436e4b858c7a20f435e4b838e6e1d3c2b78a52970320dc5b84b7f94aa166c0b18a6896fb294407582db0215233646688cb14cd2dee52b8511007e0db2555c25b155609723a2c3d30e8a10ca5bcc5910b3a27d21c3c991091a112c219436986d20e1c5334b7784162b4a5bac0af015216921c4c32f122a0f9a1c3c387071226d25b9c83316e31ccc4164b6f833a067c28947498c8e1b9c37247458e921d141e94b6d830e0f425b5c45301a610a25b4c2d905611cfe45e88c1067a277a39dc73f0e760f4a4cac46f08da0f42243c995090e296a5b3c9870b220cea5b2c1431127057c54440d9876e03644494b638e962d864ea89b086e70dbc568837296bf295413480a504b52d764198b5b8e8220b2569c0df15a52d662ca85a113e92d5e50786de96ab294c0ea8b53807a06ca548ca5504be2a441304b518e8227144de447788ea11da5a7c14f0a360c643638b4d95da126a186c30d149d037601980dd030229c25a5c32b149d2d26416820b10a229525a3ca5b0b2a1574108820f07a1057618783d1028a11ec107815d15112d16242848307a12ac60d78ab103612d0e0e881d507a92bde075845308512b5652b83190a360db2569c2d9057e05fc15848938156022c44949fb94a600f40ea89fa92b31d044ac4acf94a60b1c0a181b0959b296c50689870dbd066e01a819b14e12b2e2408aa6931f0d941b383d0931b26344c783d2958f2634561c88510e92b060a481b686370c6c52b4aad9c2e38641fe8dfd1bbe37a22c6c4c90b1a130a553c59b02c212e22ecce651c721762551ce0f1c4529766f28dfe94b337946fc4a459b7e3752520cd951b5128fe6ca8dae9477290451d4a3d99f2343251bccf91a2528d638f8ce2946733346714a13999a33a22e7c5cf197927ce6408c98886310c464949db9902324a4bdc9311d322b54742493191e22b5474348f1926223c45698e66926328dc73a48f191e217645678e3a91e3218c5668e2490c71fb45658e108fdb175c5638dfa8baf175c5618de68baf171c5608dd68b8f154c52c8dc08aa7154c51f8daa8aa71fb42a985c70bae357a3f6ca331b2d154e3f68553155a34923f6c783154e343a3c1c725154633ea392c71f148a339238fc71f146a333a38fc5cf142632fa2e7c5a90b9e32a22d4c4310b523252218c58f0862320a017c00f001a0f740298655005d020e1ef80d7011a0824041439d873a2324467839313e519763d181e714b9170e478863107be1f0c32787248b47218c32e445d93b61c7a178ca3d12610bbe17882ee80bb117402e440f8b46103a05ac5a30169016e2e1805a8883110457b44978882303424b897b1849163e220858f0fda303a2bac7830ae92bce3c18af295c72b8c5794b419d223a9259fce931d452cf67488ea2967739b47404b399cda) (ReplayFast.packedGroup 6 0x2a640864daf8fee12326d5ca110dc136a651486e082eb05d45324da78f7e1b7a6d0ca0d14b5365e3428d95909e1f245c04d939c56176a311ca5b1326188a6c7c60f0f0d015602a8a708f6b0af41598a648e170f4c20f87190f6a1c2a6c6ca5b114a362e24689f497fb2d145fe4d879b0e296a6c4c987141a1b8a6c3c8d914221ee43ff4d8581e20f426c1c5ff06d9360606f80fc8e171c2c38246758c1219d26becd7d17fd35fe52d85bf0ac535f64428c0c9af71e643c64d7985b617826bbca1b13f135d616f8ab29ae716fc6984d7188f211ec1e84d6f8bee10ca6b6c0ef14f535ae07080e707a129fe528811114fe044a6b4c93b12f92cde59b8b389acf36446cc4c13819e06046094d65872e0e6c53245a98b52173c3d781d9191d2a064a989448efb29440888a810ef9091603b807b0489358e7098d619922389c3b846ef8692295a092c1250dde2942555caab14a9357e044809904892bf6010801914aa0b6c43746c38d822bf43614be98f322fa26acc741106e35644164d5d90a220b26adc025022535663e387c507a5355e60f8c1d024a315c5284d5591c625044a94d53913a25b449f4a19943227e26a8c89d1a610e6e6dc839b1b75353e49d887910e90e5e6dd8db9072e295a56fcdb915be36ea551caa30bb12b9e52d855f15ce15926a6c96d1183183c460488392ce220a6a5ca5112da16926a4c96d14fb254c4a541b994a606e453e81b69a8f31e40768c009a8b294416d8110902b19fc31887b71029350e0c2818907a1350620f89b09a7f238c5414d3d911602061208081048d34ee52a8cdd101a339c67e4ad98a5a12fc56c84c09a73025c1f74b0d92da2942292c525161a199269bc0391a6b07540dd4d33862a2d0a698c949161a24fa697ca11181d28e624688a310e921864308a3890db099c43643ab875634b62bb856891db1e5438b878e91d323a447683d2902b23b432886da901f33cc67a880f102a299a695c19f001a0d5c01a88889a0700d41b64a1f8b0a0c5c50f4465823a047c23285ee949b340c5268cdd19cd34a61568a950549349e0738a7091130f444448a708e6b183439a8d258bf210ca691c45b12da00b2690c44110260f5a68dc8df1a33254c4a04d138e6a2a5a44aca550b362252687c143037527f60708d0c89c33a5474b84db09c107b652982bf13f907a60f481ed14c934360548a7a9a17033406783d09a0f10ec5324a6d827629b41ea4d05991a39ea31cc63907ad1a6629684b8898314b426046978d321a5c1e94a9382162a4c08648878f9228a44ff43eb913221d4442888707d533ee43c83d28ff706dc63f87fa99f302b41f64cf194a614446784cf78006100c1ea4cf1807e06c2677c5ef020133a6481831b028e1272545c14704810c4e189878c941721e4506890482a7054c0ab8a0a84bf295412f8a8b04b53396163824099c70b7c4278a55015a095a670c4e900f2042a66ccccb005a333e4b183d4999b36946e28d911481332e5288119014604425fcc5c101be2fe2426c84d0f2d331e6508ca303ce07bc1ea4cbf88ae248e05683e68dcf1b9c4914cbd94ae0c64284836c997706c406089fc960b29442688b050af932d612080c3048932ce0b284bc9953183c26843a1823a047c532413f827e05560aa8a88861b0e84195830c994f05a41ea4b7390a62dca652c315093501fe049807f047d327e529814f193b00dc116c189036108a6116822909392fbe2b98bee993716fc5664c9992da1a4449f4c9587f20f5a608ca1118212c0e58188fe926330fc621845f174e31044984b37987e2cda2eccc43187e176256dc5df15b523c66208c43187e117c5d388f11d151dc661f877095eb310457a4a3b974e28ea2e4cba70b911e0e620845f0f06344a2e8cba70ba12c565d38b148a9331042a444639882118a06acc4101a9175e22f8ba71882175c6fc455398822e9c22f8552946b310422f8a348e4b310422f87248fdb117c5d38c410fd9171e22f8c41174e171c6ea443188be31042184c9388be31043c18d0c8b9f310422f85ce8b53310422f85a88b1f310422f858e820b310422f81048e3f310422f871f19d12bfe0058afe95f7002c57d4ae38bbe2b8a2bac5df0ae92bce2ef8af292f3177c4bc4add8bbe2b7259dcc4316752ce66218b388bb730fc2ed45dd987e38c42ee4c91988639a2646cc431cd5322e33e868107a5322633e86810919321e0b08a88990b0b6c4eb44ed89da14744da4c8387a2144c19583e6990320d46364c7f8362017c0db4c79832206541e84c7787aa222c18a849e98eb0ab454e82ae8ceb19d43a6843298e706740cf83d098e31d3c3a14b118f5a3402469ca5311a617f43cc8b1098df294c15f818b036131b6429874b105931ae47288e707a52c46588876e98d336e41ce8dba981f254c6074c6794ae00d41b94c6585be215c12e4c6399e609fc67a4c6187fe10145324c5f869a0d4c1e84c5d94b61f2462dca2913e92e364ea8b9d1719316615d841c8e3b296c2ca871c98af307c3778c1c98ab29542cd816304b1314e0cb82d90559314616d80d10555313e22f8c410b5229d43d74c4d92a61a0c4a04c4b930e1b8a624c96712950f2618d83c90c7e23f2623c14f007e146c0dd420d8f721efc52a820d187b0b641574c3b8e062bac3968c3c95f316fc4c0400b98822be46238c8f188a)) (q (ReplayFast.packedGroup 6 0x16d409f81ff0a3a23cc58e8a0d14a62d3c6978e7a827f07fc52b851d14a623cc698852508b63a040ff8a530572295c28e88f313220fac0ff8a530572295c28e8001011e04fc563814f18fd0fae4a98879141623f473683eb0806101c20084090c7e32d41ea803d1d093a065a78e7b029e3a02742c1e9036504fe5298cbb027e00dc1e84e8191e634bc18d887909392b1e30c83f707da028c1ea499d9322275458b8239047631c44be899d14a60ae452b851d0002327c5d6499d94aa23cc4c88d9f0b12295c28e899d158d2c762c4851d13322b1e5088e7a933b29544ce8d9e905739c4528899112fa14744ea8b1714a62d8c11c823b18e226c4479800114ae20ac2df846b0ad120ae58e82b91cfe29546cf882b0a3a367c5148999158d20ae2c48999105639ec64f8bac9cff0b6c667c1f318e920ae52880eb11e626442298621142208043dc86e314aa168416d80ad1a8a02fc016882b04ba10840498cce9cfb01940864b1d94ae23cc4c88001043608e451c8885163a295c52982b9193d2c765288a531cfa108473f832f14a22c7468e8a551422367a73fc2b9175a31d416d8a551b3e162473d8a0c9cfb29440758df914a539ee52982b9029e2a7c63f81b70102031c4458ca507a939b631e8e7a9c53058409e4771991a1dc46208ba708be218c7144579991a15e251dcc8d147516666468598961f32345874495991a12522a9cc8d0aa5171e64685c6969b16140a7849b15da1272563c31b0dc61624563814f16992c765bc8b1d1cd939ee50888fc9ceb106c21083e69ce72c743714e7191e6352633c8d489cdb16742c886e29cd722541038a54992b32541ea4e698e96214c3c54e6785b20a92732c0e900a229c25c4c0eb0cf62e22731c96d0e7d39860ff82bb1b99397e5448e5d8bc6196272dca511a8302b46a2407193aa3502036c06d00e20f9a03ec3f100fa0f9a72cc51307a2263c5a54e57885e0e7c214462194b6237c3104e55847608ac3078df69ca708141de80a913d539460a684cd0945393e5308df497873404526880d178539364c589589af72f4c4358003111515a62b98591076a07fc2b44c538b0a09024cbc51d132e121c24e4b9b8c0e35ea54acc53152a2e6a725c60f10a60c42724cdb9119e36ea723c7ad19f92e265c4885714a1391644f860d1179390e30387990f1539062fc83d29c7f1efc5b94e3d812203f205fca5505b6097405f8256923b099c123464f8c9e169231cc6390bf521ee48e887a9c770b6c12b4e3994a2295405082db0efe38de049825c9c6b028457e469982c61a62719c26b04ca2992718c0a10ef914163e185049c5f1d3c39b8dcd0572294a716c6450c5138ae52a826702b6097a713c7c10f860f4a5cec2df05551cbe38688070f2a1cba5c5cb9d1715341e2228d069bc32e4c5594665913a19926e8ca0d182d347e52d88df13e93476056845307cd32be52d89871bc1323668f82cb1a39035664680d51576325a06ac0d5195d2aee6508ca31576323a6e7cdd11b9e238a712c8571abd38865c2818b14a5387615c80eb03162a1a70dc2d107ad03ee12080fb048538460fa8481190d383e2148439085a2992344c6890d1a0f4a706c6330db5357e0758a50848b357c12280ca962f26ec58b89b09c0f17040cb82b089772944229802c887b10f429b832d15da12ea0eccc7d13e6294c6558cad03b2323c4ed4e0581be0afc3c04dff85be0b6c5d2878a8f031e04154495592aa240268cc2751a3137ee4718d189bf30ae45d682a6927f1a54331893e9bef107c3c34b6983e62da25adc8510cee2d6a6f9c677105937c67098e1514c237d452c4ae593aa1b323b9c8df08b62b94698470f94a61e5438787729bab3754219487b90f62c0a54bc21b152d379e4488734886b10d45324de58576037c1534de398d6353a329ca5112e6194a6f0c8df161137760758c02952f0b9c54b4dd799e609ec67a4dd58086295a6e9c8a3114a1b5a6e6c2a715320ab2584ca0d1b3d2c0652d857315cd2b265848b0119e633d46758cdf1592337235fcd710ae21582180c6bf06021af26d1c2bb03fe0ac26cfca5b0dbe2c7c3714c3d832e30f2674c6890d1a1232658c147148d2cee5288c070502041259cc87d19d1297e528851308a6258c52f405f894206dc0d8805f111517762ee8b3a8b93177459c45798af217222a4c549195d323606a8cb09677323459d4d9d991a39f22e9c7711c1e38a22e8c5d1174e174c6d14d858ba2367a648c5d11b391dc63b88c908bb738b42ed484381de36120d6c5ff03591e9643587a90f4a292a33dc0ed0cf6294234ac0ed0d2a2942165c2cb1086294a349c0ed0d262942385c93b0e152ff600a8bfc9a9f08e46a74dcb85762eb41554c818cee320269fc5c10576037c0cb8b6896cf121c5b34c4b889e116c22b8dbd14a1274e1da8d3e90c3274c4304c479896296a5c1c2c7188d2dde3a58b82871316741c44b658b7e2dda563c31b1332053c2c4849c91df23bc563417d82fa2d920cdc3570335304e0288c1282a7054c52b430d869e11fc1864d138c12344a5dbc8c913ba233c64a4209841203bc1db8a8c92e325c45db4dc188da0ecc19589e486e70dcc52b482b8402063441582a493e72bd44f94dbf8c6619442f34dbd92a619e44a24db794a202840884d799af229526dac8a511460f4a086ca510226) (ReplayFast.packedGroup 6 0x13d40d88a57006e31fc2778139130e128402f84af027a3964289809f813e021c6b64139849e129c040888a81f7128477d805e80cf05943c7406189de139c27989d9093a129c1238241048618fc1e3895f11223bca004ca8305063124776814f09de139c27984f504021f2452a81d30c7e03ec03380fb0af616142c085890e96074c31f82011dda1f2452a8a2f0fa21f3c44884f30b8e295c0a784e709ea27644c389bd0dc6267c58183af0572092477b82650b8a018400486ea80c33bb43e48a55040213cc52b84e7086a0dd403085030572298a033c4a10b3615ec2c08a57057209240c98451027200f41b8806703750a0e2788ef4849f16242b986de827309a452b886d1d96059c09c837107d20fc401b824f1512144a121c37500c2059c436419384ca295c21a806114d503ee0e9863f04023bb43e48a55029e13bc27384f3094e090c07d819304d23be20e9c2011dda1f2452a8a2f0fa21f3c44884f30b8e053c27784e709ea0b1427984e71d4a080477687c914aa28bc3e887cf1122053c27784f513b2261c5068b510dc616841418ea514aa171c52b853113f6074c3cd84a702ce21b4555897f07aa137c20a42838506161425381670e450a0e776898713b21f443e788910e9626f44cf8a0d09e6139c752837b0f9229542e38a5705062c0c4af83af06da010c36283030dd60f3c42a873f0c1e2f7c52842c5894212742c4874b0a523c041628f03091a183439a8efe9e070b1452a8a5713b21b8c4de85a11dee1af44af80611df6222a780c4f30b8e139c3cd4eff9baa06c277dc4af16bd3bde2ff876903611bae4df89c30f9229543758ef68f3715ec20a41d3858a074c0db441594ae10d41b6804312a61af219ac79b08290a0e50686bd1de623f419a82830e013be652b8529111610d40304ef797be294277ac74b18da20b4528884f1c3a2952779c987141a26f44cf88fc9de31f3c3e88891089626f2752c37512be295c2e38ea506e1312644e8c489ddf053c2b984a69ddb296c77688e309de13c42c8833a9ddb13bc2788a5b15060ed42c8833a94e301145384eeb90a618246fb4809900e2022774c9530d0a2502017c037005d05160a28a889dcf00dc73242d5829e15cc24e412185aa04846db4ee592e62ffa624c9530d0a312236ec685105905e6528867712e61b743024173894205cc24e81790941171e52b843716f5154e65b8dcf01da154c5228ebd0b8d30ee75d8af318753b8e2438c0a9dc31eb466e4edf8c061eac7344edd99fe332451946998b361a6276dc60f05f21cfa76cc96d113a250a76bc82116e53b5630789d50f1528de51b85789d9f294c01f8ece9a3f1f3c4c98d1e9d9f294c0a28ecd8a3606c2654ca5112da32a2765c16901e60f52764c8510f662d72763c64d1d553b1606382489d870be47314ec194ae146c1b54ebf94b6237c6d54c53829e314a75ecadf1b493aee772859d1dcd2bee65b8cc315f529366768a4c9457294422a82db16fa014c1e88bb114553ae60b2859d15ad09fe13f827b07a93ade0ff8b00997323544a98900996f32dc1008cb89623295466f8ceb16213ad652d83b50b2a28b2534c1e10c1a29a2516ca5b145a1572554c4a515521282759c86d14c528be2ca8a2e9d6329e45284eaf8b7e1b8a756cd051d193aae44c889f07a52a6e52d859515353a4e2ff836c9a0710fc6814b6d85b635ac155418f831e2db2391ca5303160ae463f87231d253aa651e8a3a8bff17fc0218a52810702ac1d280829d4b010c35e4ea386320dd274cc683113e1cd2749c86d07aa02541244e9181da29d45298cc71aae16a2745c2db01d62aca743c573048d3a1616d818b057e03442de82b097bf170470e4bdd8b822a52474c3d311d221d2534c8911645163e2ca8a6884c321b413042818b1e03b65ee8bdf050203b45284e4799a6339c7234e3b815a38ea62bcc911b612ee62858bb895df0f4405583e6945f11cc2dd83b5177d28b6577856290431eec3de83d28fbf11cc580458f8b1e041462b8c088caf210c2278e568b47065c5b44491859620846e643b1857207fc24842fd85fa1f7c1d88657145a168c5174e8186360c646974e7382520e542334e7180ae01941b84e6d809e00ac1b84daf862a1a6c55484a4886b10ac21a4d5f989a36ba505c0a3141508b65298033045932562018927192934f62cd8bc50dae29522f3c0af015a179c52a49238b36248a65fc32d0b3632fa5dbcbb711bd0fee1fd80a307dd32d64c183d4976f1a5468d8d491abd2de66dc89dd1b752c76056855495c315e467e8d10905736e45db8dba827f04fc038867f1055282e20483ee905727544d8874d027e20ac52a86d700e21d3c58b8b6312fa23d41ef8d1b12a63524446894b015e116c5288b7914a6147415c899d0dbe18845668589029e31fc5058a530572147464f8a569417265464184a303f634f24cec1ff0b7e3732415c13f00e223d44158a511a9120ae09f807111ea20ac34a80eb0a6a254a415cb6305b627544d8874f162e0fac529461d9832354a2aac3e715c20fa21f5c2b90c3904fe4c88b6313aa2c5c11c823b18e239c4528882b07d604fa2a8c09307a9153673989f487d70b6c52988f3057207cc15786950a6a254a09fca57105639c4528899112fa275458b8a5316c608e411d8c71133a0ae40ff8dcd0a9a15442ab85ad0aaa)))) (q (q (ReplayFast.packedGroup 6 0x26942468aa90bfa18cc44686510c86148c26484ad095602bc52b83d70aaa10d41a08d83036a0a0a10bc7991ada331409284f509e203ac0048a5303e629546ca872b05a6073c46f8abf03fe06b20dac1510ed906b6291820109de139c2798acd0dbe295c5548589050613240da8219042e299477c80cb8146048c1ff80ca824b1e646628d6d0012294c39b84ef09ce13cc27a84f1048603ac44e8735024a261c2468aa910e618cc291852909920acc15d87710d7904960048a5313b213c427a84e709de1e646b68cc50486237c44e89a71b2a37346f284f509e21e64075800914a6365439581cf057a0acc27988df0e6e13bc27389d90d9a04944e289c71446289c554824f1766132424e840b02da054438881ac934f03ac2298a55015a0b6c3958c6d16a2269c016888b1551269e0518a5516b22bf2121c799198a35b40048a5309de139c4d3873511be090c4c3899113ce2aa436b8d3d095e0882121c4f109ea35b43cc8cc5134e090c58f87c91b9a379409242438f3233146b689a709e613c407584f50012294c27784e713b2295416d872b16a2090c55442219c762952092c2bd056614a4291879909e613c446f800914a613bc27389d90d9a2714554856909921b8c3b88ef905061714051812518c2088411980ca9b9f12bc2fa49a789ea13c44ec89ab134e226c4508ef10dae295407582db0e5535b63cc88df1ad935be0788e5896bf280c3704881910221da121c4af099212ac294852314aa090c5af82cf1df123366dc88cd1b7535b65358a5099ef1c046364cdb876a10dc5b54cc591be14d25adc7c916b52a461ee854484872954548826b14ae29545488265086a090a661c7cb19831c643824cb794a61cdc4e2870e9927077c6f34c8d94a61e5438687748f331e640ff8a5a979b213c4164859909221645cc479989de13c4580476f876a37ea2feca530f3217f43b746c1991e2f32334c96d128d191e22d8a51083e183c42b8669139e191c4488c0c85830b043604c4f84021f2415c82a690df258c4374c4989b21572621c9530d7919463288e0c98830b8442f4bcd88622f32561c879158530fe4bc8c3a98532f4c1ea8bdf9c12100c7054bcd878e30c40764bcb91aa3122302c2530c092ebe401894a974f38247058bd319ee21aa594c6330e4d055e0ab83e895ff21ec31c47a388120f5218fc7a30f560f5a189c31f06250bce52882f3060e3952575c1431c2116862d085930dc505e6528885302f109fe679827f19e92aae6da8969129525fe29783d08b4b18042258d6f07a50bce52889730c1e1694179897b912225fa3b8ca57086a3a4a297c14315110b461da833a85130a24168878a801313bc27384f509e200243b8897b14e214bc4a988df15561dc429788df12a619ec29a4aab95d62aac6af86de95d7080415c82a6948b114c5e64a35985223b40db49fb8cfe2f2a297c97b09ce13bc3b88a7113f614bc5228a5111be002451a8a56955726ac36f4a3584022f5427784e709e613d427889d903fa1cac0fd8ddd05be39645fd8a350c221e2a538c14f050529ae44e8d48948b27ec4bd877109de139c0a781fd03e607ec1418a55148a237c3b84a459cb229141ee8633091a367a522c77112f627ec10084e709de053c14181f314aa07ec0fe8e590e4e0f742468d9e946b0ae40a78c9f006e1e740dd49fb8a5e002427a84f105720a9a3c4c31f0f1125fe307897305f235f2297c0f101de13bc29781fb1cb114be27384ef0ee2053c141800901d6294407880ef12f613d427889d90afe0b7c296860f0a5e239c4728df702ca25fa297c0eb14a2183c27784f5133e04f4643816514aa14bc4d68d9e933f03c407784ef1cb125fe09e8e5892f7002427883b112f6254c3b888df0cf614d24bdc1ff12f500c60188a7092f70ed427784e709e23bbc2558bbe926316241a048f19c121004705477194b607fc3b8486390f2303a40fc8c907ad1fb646a8967128d05ae52b843514ca0dd40b584288f5f0ad45d7445f9546117c3cdc3fd1bbd1e0e60e8d571ce20f523bcc60d1ba91dc627884ef160105d657581d282db0db41b8816d02e91cb646a89691b790026342800885071624506849c8013002441a8eed0f7e237c1418a8280133bb446f800880b3184402c45a9996e3a42076ccb701da16a22eccdcf196e03b43b8445f9b9e03b465b8c8d0bb22e9c22f8c4110c6388a392ccb701da313a390ccb701da373c64689308bbf373c65b80ed191a177c6208c43187e2e9c22f897b0e411c8e6e78cb701da3234478471f9b9e2912381c0ed196e1e0a375cdcf16511b166e787788baf373c0768cb7191a175a2e7c0ed196e28d2298c0ed196e1c92281cdcf196e03b464687ec886303b4218441581da32dc64943cf81da32dc2e7410581da04121e3ccb70f5d0e1e65b80ed0e3d0b1665b8afe801732dc0058cc519b5092675d870283a73aec39641939b9e376209cccb71985018665b8cc08087373c6ed40098a462a0c0a784e709ea002416588370362295c01b81391dda053c27384f500120b2c41b81b114ae010c3e8806113561234306838680c313d42738eed0596053c41b82010f921f3c3e8881f14aa01842c485810ae615ec2c284ef0dc6168444880fb1dda053c27384f30326276431f89531de5064e1248529032504e609c8dc1175904e6776814f09ce) (q (ReplayFast.packedGroup 6 0x1a5433f82db07d61d3c4d88471136a24ec6af851d05aa296a036ca530572295c4ec8a5501f203bc52989d9076a16fc28d825516ce01b43a7889d136103be52d82ed029e146c57d8dc109660a0c25084ab10ce367c256899101de1d3c0bf81851a86144c1ef817106fe0dc20b8c17108a6191a0b8c3e707e202a44c18a5110ae3b5207cca5514ae294c44e895301f2254c44e89410cfe31345298a5713b216440ff851b04aa24ec43989b10e9e053c2b98afb08d6129c72f40f994b60bb46af8d9f029e146c6ad40ef94a6146c0a784a1095e12b424e858110ce2bec6e08bad09560ae463a8c7f03722ff40e783f101f2111c0b9406d8b7e0ed40ff8a5514a60ae44ec8c75054e073c07780f1168a05c40ff8a53057231d40e7853706fe01b20b8cb4b0286291c0b882eb05de14ea5a5c0ef1086317c5a54d5b896629c2253c4af094d354e5f98c7d14a60f1c0768ba9140134f60c28e2895df144c577437194ae0d1c289837107e12ff66e0851316132eb429744b3890e12a46cf8589093512ae25984ab15510bb652d89871611095623582d4816b0ef464f40b3814610241f4406d83fe16441968a5305720ed42df834718ea1dc41f3807d054e095403680f101662ff405a814305da0baa087c577021d1ede28d8e7a8cbb197465146358c6a1eda5fec5e317fa0f42688cdc30325190e52d8a110f861b7a0f6c03f03d918a63218628871f0e3c7194d0d93b60f1a102c203040a0f42671c03f14ad331633f8d188f6f1edc61c4c8581a23212653ce091c1630a4203840103d1327e05483e6993b1f1c5944259957a0962271c4e31d2d325653c8d0c98830f1c6694c3b92c621b2600c8531b1d2f460f98a9e97930f1c5194a739c12382c5e98b5883a729cc0e9471f948220ac38f4b59925a325218fc31f07a905de6e181931bd105c60b88177036d2d4652982b902fe06e2585c27f15fb00146904a939942328c663831f87ea0c7a175cdcd055a06e407c82ea8a7b334c54942ef85de14f257dca530572327a493cd051da6249a55fcc9d14a52a4e66e8d3b19ce3b72543cdfd1ac5286e50689fe93f734442bc49a7878e334c6734087810e29ea1f8c3f100fa329a4cfc0ab151a258c04383d486e3295c01e838b06e125ee05680be924f3a3474f8add1875220e52d8e270c4104be0978a6490e7227409f479b8b022992135c1f30af609ac54f4327864e293a3ccc573029e146c6b8849c8f07146c16a40e381c602a408544e5857207fc62044e389c613941ea477581d630023b8c2b91339017e529814f00bd1db64278bf48e4f0b7c4278ce314aa2af405682588d3b232444146899bd637f46f8879b1c25066e0518a7e819f0144067819a8ce71a241e9860b086519961da843701be10a2328c0ad1525193e06882bb150d15ae50d8a1714cd13be528897b0c1e25cc32744d588722a3a267c56b0ac91246520871e835b037c06886951aa629420b6ca57086e0db20b5ca9314a1049652d8a111b4d0026278800914b613bc75b4009824a1a140048a530a5a1cdc29481250cf613bc27384f509e2276439582df02d608040ff81f3157e29540b688df05a6227474c867f13f612345018a09050626044de81ad02a2289c4e08d3112c2200c388883b0f1e1dd43ed869d10d1102e246898082db049433c8a5082d713d427881250cf61cac16f800918f6118c06a8afb027214b46478c9714a629d4655806119ae2b2468484950e6e14ac6d284ef09ce13cc4ec82a705660af415d8bf30502276c1e38cd3149a34542cc85d109aa2fd424888df05b63374673895302d60024529873713b227144c384ce82d739bc5548547099a132c74184ab095e35ec5d9824308160e5c5938a6b113a3a6433f8c09091a26f46c887831382271c64885cf1b6233fc6e38d11008615e43758d991b5a370c0c98def1666194429484c902da1134291816b1df2144c05181231ab5194670f86651a622cdc6fa896b167a38044078e17147a364c51d8d0514823a3438f8e9f1bd637f47098d611cee3a2474d89790aea30ec1248ed117922efc2b981d3074612745398ddf046a33242ef44d5824a19ec27a84f10e56295416d867914a1133e44e89bc8923049433c8a50886b29443078b0b12e610d43398d7c886b192426a433f82a20a0a092c95302490cd605083d48433294c3888bd0824b1e64662879911be08640048a53024a20dc420883b05961e6427784e709e613d427889d9086a3b8c4c389ab134a26b455484cf095a12ac2578735091a0f7c319888d015e1db40f981fb14aa396439386510c8603c4528872b08a60b7c2aa83e911da12441a08927140623ec5d7833f06691db615382431add10d60048a53024a20dc21a8a6b0f32294427a84f101d61cac16981cf03fe0b2c0d6449185be2fa41eb86070f1510d60048a53086a049441b82cb09de13d427889d9055a373415382df14a203bc078860f0d4e05941218e58886b0024529812509e220dc6ee8a6b14a108660048a53024a20dc10084f109ea124416582ad054e294410c82df09de276430786a702ca267c121c1471511086627784e709e613d42788c0a842f36d468d41b585b603ac15241258012294c39b879909de139c27984f509e235b46628453024a08040f980eb14aa237c6ca8ddd0e560b7c0e782d317ea227439a8217130e) (ReplayFast.packedGroup 6 0x36e46dd8647148134ee663817095e329447638d4a825f07fc15c8d6b025d0a2614483d68f4334ec4fd479f8f3e1e84533460394a20a24301455f95e2157a6bdc3df1a853546754844118c6354460f8c1d140204ac002827e91af262446b4d71857e05fc0974d2b820a276a56dcdc70a9122be1da8ada8b17226c44888af1a55136626c885e899f162c2674adb8b221572329ca510c1e215c32946f182fe0ab2272c17f09c9102620484010de10c8673c8e891d422b742ba85cd0b06074c56d85471d3505a60b4832107d135be01883d09adb02a40894073809a01ca255ccc919a2284c2554d5f9c06385a0f5cca103d6328a6adccc90a623aa47708414871f38cc1ca838e8c7309bc12586389aa711ac3c14d5198fa294c75484151026197632e8ca09a9f350c30d4d2b8e3237da68bca29182d169634081df0b4932c610d823b1bc52d6e41b8b5a9473086c11c8a3892c3077c4b04b1588de07ec65845d18022003c6954495892a1742587cb0f16291bae24a8b148b9b09242e645a78492169a021c0430dd532b60218dee8a93010c6f641398a9204e206ac0d50271166668b859880c332b40304a1981a2286232bc3470cad083e1078a548d7f1afc52d4c239b6a308a5a4c20116911b8e3718a5a81c7038c528410f821e296a561c8df14d5235e46b8ac2992707846494d1f9a3e296a681cd0314ad34fe1058e848a43148477b4a6983be29a2517c1f9145d14de23585369a2b170470e4ccf8d2238fa54bc1df152d333610d8d4e998b0b646ff4a1f8042007450f4b4788d2060c2858c0a947707cc69f463591c218d2381c0cd1ca514f6381853c805f06240174a19857e2d1a468c08b11a106062b9855e81370d4c0c040878136021a26fc95d1431105620a8a3a8303060477344dd89be13741ea44e389c63a52655c84f0f6620b2552ccfd146d04860908a508e072a9472340b19cda39c4058438f871e21b22bcc7030af1327e10582db10bd32762b98d710abd2ff615c8cce979b19fc34183d29783259c6a842ad857207fc1564b6783e63a2a5acc57317812d4e1e38a129557259c72246e394121b8a332c5bf0cc929de4a98679155519961058e8a83b3076403041939b8a064a2c7c5ef14fd08462df8664841f16441da8a511a3a0cac22980ad0b1e083c1088a7914ee320a5a6ca5b091a04925a5c48708d604925a3cd4315092cbe52982bf030a3b3a56fc74b17992a9635e8cfc82a7054c2f747a38dfa1e8a549ca5b05de367a36cc96d17fd12a642b84a88c07180c36c4a8d983e04ac60e4a479abe21ca05ac457016928f645288a30e1525861158cc492231294552849e805f039c017481f929a25844a446f183d20f52097c2e1056104b660e812d025d1af64068cde8ca3194452846b79a860a9a05dca5b076a3ad45a3821101751ace52d820b0b7e28b2354c89d01f119d66ce8e8c8ccb113c1a38664856b0ad415846739b72232c6dd464791920e4c51d8a93179228f22d4cbf318fa354c1e380050b5117b66dc8dbb1c92207a160c2c10d7915a659d8281172a2fca29dc19315be333229bc5bf0ad1146616d83ea89670b4c5d682b0895f053c28c8581093912b60288512895714f43d68cfc89531c6472a44a188a6327a238ca5b08d60d72223ce091c160f36200840714c90dc6529803f1d990d7675b8a5a85a3296c2c882d084f709ec52142ef93221b5c594848c84ab294c28d8abe82e734542cc40fb95f62652036ca53194e2d4c614405f94ae27640368173088e0dc4238805f14ae111c2388dc102e60dc412a8a5b00da276407d874b00d903ee4d889b5090e264c4c88ce901f6296c3e48851105a0f345298a710dc20ae40a78b4d13b20bbc64e8831094205fc77586090cea1fc43c586b70d521acc1d389010dca0d7437844a194a6053c77b867281f72aa425784ab14a60ae425080fa80bf1d2c4d88a5314a2121c55484ad10ce370425584a9090e2aa425784ad08a612ac52982b915f6017c5fe807c895329442298d4305220a7c1db80a909760fc2253cc6107d1128652a8a5315f62eb46a182910bd90bbe52d87c905dd11c61b8806d13b21d2c07c4371888e095452d817300da295c529847114a2114c1b8825514b601b456687d10f9e36d21b8cdc1094e295c6e08a53029e12ac52d87c909660dc45548993191212b4257889107be223405784a107cd129e44d88a10e020dc4243848d05720f7c6a180fa89432bec6a18bfc88e3294c0b9844704aa296c0368a5708e23704250889b11421c041b882b9090e12341ef8d4301f72954529814f095606c407d8037122112860a78a5b0f922284177447180da095452d8acd0f9e1f446da4447950601b21b8c14f14b61b7c1278a710952126a177cacd14b63274259848d14e21b7a175c40916b109564ec8a5302e60954036874b113a03e2167c14f1d0d06a652b803f02d905ce52b851b14a504fe44e8987027d05c6655806081f326d459789b081df079c2a7406d94ae294c4ec806d0b3607cc07781710312061428982eb1696146c0b9806d01f2296c4c3887282e72aa40a78dc1095a12bc24e8d4315de16040558a8d0352111c1148173059e098a175c06d01f2121c4398a5a82e3294c15c806d13b203bc73f8a6b14a103e64ec8a5301de07cc2df8e8b14d62942077c89d12a629ac626894114a2))) (q (q (ReplayFast.packedGroup 6 0x27de41b8e6c89ab19dc26a42038406296a457c8af14b523ce3d98d7c8c7309c431c48d194b627dc59686de86530d14194484191ea30e226fc84109bd13be0fb88d0884f23cc51c44199c0a0762152c023003e331a0e6c59b07d1071e0b281c70f19068e01f8ace826b23d45c34107820e04d425c40c98b36206a05dcc3b04c5016e02d835114ad02de19788851245024e25180c9036d016e52b834d06a6109405d8a5717c60d1c4ea834d06a610642128427114e0a9424389870b362b0c52880ad05b62df46a28d0d0c22016c056859b039a13ba02dc05900b6068c73389b51966147405b884f017e1784049888b07aa0c5455440b79cce0b6c056859b130e121c7488ab30342058405b82630d3621b2659c0ad0b3627543c3816504c6024c4458cb3064a21b2733c74f0e963a42277c81b05d2125c2a842a597c60d1c1a68353084a109c4538b6306aa21cc3a3874f1d220a947338a5105be19e42774e938e6e26d2686ca51015a12ea61fc14f1a19191652b803d187d18ae31586449a1b146c3634ab19562294a616cc2d14b530fe1c583728d831b046864aeb908227e24b8ce9b1da230fa25fc4c3155e12fa4b7c5c115d5244642a8970862f0c5c48843ab8b7a164c1d546e7914210ca2beca510dce0f5c324857c8d1b2944304868d12dd032663f80c88e8b22443a24e5d88d217041af8e5c9d230b6c5d882a49d0f1a4468ec96d01fd2cc65988a5a98bb2714529803f14ad023604689fc86170cac18541ed94a614440f6426184c22952598cda9166231724a1ca570a123a8a194c32906151ace52d83b50d651e2622d8453128504de52880eb08a60ed452a82db1a3a1e24056802d026e02fc1ea4d0d991e294c63d8a751a19173e41e8c8c8883173c2208ea898731f3461c432386460f52313c3d5062a189a337c38713f513061ea888b09810e664b3866e872338546b0438f94a2342c1e880510201099e1338269071e0e441cc83d49d0b237c6de42e982c60ba4131440791be2a0a201c407080534be46f8d2e9ae3294408c8d7094f702a453d488f829e223a32cc65914b5384646f8e1114b501e604b807907d9015663c805499db33445888ced1785353e15f8d4e8c33007c00c80a30c320fb273fc59b07e526ce28989228a7b113c196807c870f0a0457a8c9702e2334c1c3853d078d1a66195847f0d3124ae52d88df0dbd0f364e289b2800f24941e6892b000d1af629886bc8337294408c819a882b337c20a4e7981163392738c46911162ee2322c6450db521f653d863f12a621f2663ccc714ea294a736ca530596053c0d84c2d8f9227d2615c1fd18b128de1008c588af330ac529441794a60b1c616421d846a08746e642d78ea2105a093ca5111162e5c02582d7024e13a2255c2bb03e631421e3c28115ea325c0b889db078e12ac66485310af23b8451b4e5f8a2230da72ec50b186d3966639864e9cab059419784b88cb3164c32c432391160c8c261498d829a133424f45af94b628344c645ab8af616aa283ca5502c6161a26ac85317010b3628385af059a1352672c14f19c926364c686de9c23238c46f8e1089b30b8426c424581220912729c6911d913926054825686b70ecc1ad49c98d8a2caa26fc9c909bd391e31986c28e1f18e42fe870f07ad38ee52d87bf0c41369e52d8a0d1b4d37ce41b8df29c630ba452a4da994b61f246d44e25832e170427f4dab94b61efc6d54d899b12296a711c9c113792f864b68eab01fd133e741854717c1105e20b8a66891f123c261427d84fa09e41ea420388fa133a0bec20302f9119e08f8466898305642604e1d9b6a252a708c1f90b2a1962702c9f314ea05c26ffc5951cb9368e2de80d11b4537ee52881191c6136e622784289b47065c1708da2910f261c4434db794a204646db4d2188a6336258dcda5164e2c6c6dc8dbb1c9236c44648c911a4233f667e859889bb307c60e812b09b937de24389b089bb355c26e812c9047208c4d84df19b8e010a2ebcea9101a356a22fc5d708bd37b652d846b0b2219622e7cd5b0b9e37b26f7c1050d7230226f6c80d1d51378e52982b91bc507b60f68a529bcf16f446f8a5a86b70d6c1934de3829e06da51eca3d01f1376e4098af198c619724e7c84f14a21a4430789cf15e22c32216c42d172d31be529850b029e31ba5e3c24b10d52bf65e18afd178e05c269dc2df1c4a2aca57ecd0115fa34ea6bec84f0e9635f2043c08707a137664dd89b50e9a1232615c2c71855371615c8bad1b992e965d28d4a9b87294460485a89a7734045e18c631a75369e4c68d9e9b3b184406644d58b0213522e6c5cd0b051a7634e83d69afb20d436e4d718146044a497c9530cd10bee09382fa8f130ed43c443ab83f20eaa096c12d183d1af651b86bd0af1200630782f88f13114c49744098f122002201c40308111e9e34887a68bb7384c2ed4d6d83fe35460688d7099f30b645fe46898d12176a220c44114012c36528885312da3b0a575c18b1c092a666c28db08a5f38542ed4187830e14ba003c00714cd16a666e8a551992323c63e8bf30502276c2d44947830e2baa2d4c5a914663542497c59519f10ab60c583b115320ab2334c6790cd1233e34a8d6b161a251a2eac607119e2c8a066ca51019a35b22e3ca5706a2171a2d3c5a70ba90bc6178892e8c8f364452b8d110326) (ReplayFast.packedGroup 6 0x23646d5446194a62714230484181360f42411c31507a91d560f88c608d6b199435c41178236013408b46af98fa20dc63d860f0ece1d5435a86bb0d5e1a944b68823160a2954696896d12de2a02411c17f190a295417088411db22fe44f08991152106067768eef14b616fc4e98b9313aa296c0ff889d1046121c0c04a91891a264c5484ef9975a27aa77bc0d91a853bd60c1850b1dc539262ce8a291c9133961e883df011612341278ce49de726443a148fb91f6240418d8a709de305fc32f4b5f94462d7a6eec5c11bb9069e0bf81a7191e32847654e3d823238f2610c74d114a3082777c41905022fcc35d86a511be25b444e894a9ddb10641408bf30d76227435c4eeb83161e0236cc89d0db13b3644e8ecc9dcf323c53a8eca9dc333b40b94bc396222f0c6758e7d8c9e3372198c5c11bce2a0a18ec331063a1e3235bc2b90d6d0ad616982b491eb148c2948a648c5b11a4433424791ea18b2061ca530292030c12346c18d8228ca605ca55014a302c12e45e5906220e453343839cfa0e0a241c0170022296c24185e49dbb05943a987869b630fc42614b21911a0f4a13dc45b1a6105f6242817c83a307440a4827a96332c645908ebd1b61276e14089da8e93183c42b896d113a1d2439f4ecf8bde0e8419288189d9b1b644ea833d1a9929f646a8a7c9d97325c0b84e4792a619fc723497b92f62952764c1050cf230223f3c8a5152d1f8e3f187e70f0d0506237814096e3213c5b84e8794ae0d5c6814ab194a62ac40d781e71da916ae52d85bd041606740cf84f9154110e60c580eb189e345452a442d887210b20eec1dd1c6616aa6a0ca5108a63502725c913122a22fa71ac94707a11fa63c587e90f1934d66d7886c9a5b275444e89b48acf296c2c8846b0acd05561a481548fdb254c3f64cc193aa1aa2641cceb1a0131fe52d859107461582585ca8d16150f3649d83cc98a7296c2bb81ff074637b2397c7170e5d302e03d809907d9266e4cd8cc096ab27546c74605849618125a8c59d1301181612686049503237c540494581fe254c452827512892c3652a859504412b564718dbc912b22546414a078b2234b239cc73914b5031e22e865a8187030c06381b693f338d452a491d906e1a4e3a086dc8cdb008c00f8a5302922d0c5a841d596a20754529429b8a3a27145aa4293938620e44ab8a0713f10a1e44e8b62848319b452d4069852601a4235846d08de296c6b588430f9e1f445288db5050e01a4149846b14b611b4237869310861f3c1204287932a0f744b6893e84830f7c10b40fb829a247205ec0bd037501a6149806914a2039c070899480d30a4c034846b14b501a626a8a5314ae146c52b829309aa294c235848705360a1c51c80fb029e01a4120858912550dc6529814f06e1217e5028a210dc115c63078b0c89af12344d8443f8ae2185a0aac509186905060a081548847142460543178a3a14244dc42a394ae10fc01f8ad4853f314c2c2814f012a31fc18b429385360a7c26b8293050e108c528885f0546101c5804c878a12002427f44238536135c26982a3084616445df47a7807a34d226bca5b0f4e135c528405f80be130a3d3ca5b01d6101a26bc8df12a622743d344d3913a3a1a219c8a5086511960a38c868743119426984d707410e4e1c98a568513392c1444ec7815e02b4761ca5110a61a445d244d19d56259c45e42dd85f2134416e83d69d772e44660488f861e223a75bc59b19053ad629184c7097d3ac644c8398864f0c3c19346178b22185a0d1c1a314a50ab62de82ac8e73164439c4ea594a21a444b682f885330f5c5f482990f193a8e52982b915613a6e16c8506923f2eb46f2464b8c96247c48d456981aa04e42318af5191e15a463d4d5d8e6e076202ac0db006a0152547c7c91ab9220e45188a511050b0e1618a8e91d30f4c44288e88cdb261c336465185b6194274bc2df109e0aa20a2c21302893a462c883a307ed16be52d88e50b5d39b61b3803093a3294405484ba8cdb283c46843178cda0c5a405c9cd13a2202a733c48d14b5386e234852d092e386c5284e25810239c270dc81b098217bc702c04b020137fe1b38c129afb0d44712445988b2172a68bc1d1029606ea659ca55015a098217fc46905fd1dae44e876a993b350c2b746018c0210ca12cc25904ad1566100855887030aec5d682ae86ff0e041bf810a8ab315644fa4c3989562adc6424a1b9452286a46bc89b11ad157e52d855f0ac5286e46c898714350fce196845707e50c5e1ea888b062d2fbe52d84730b7a0d725f1c011001e18443078eb117f50c062e283011c352bbe2cd8aee9727296c23e85bb05a117fe2ff8a568c83296c63581248c5b18b432086da954f0cb455348718306302a392ca55004200640f988708d830a0436040ed8e4a03b45294b87865a07324c6ce5115a2263256bc7c915bd06060c08a5a92ab255418d836c95731eb44098a5494ef15cc0ff8a9e933f18443078b9302151af62298e56827304e465080d508c631f463d8ab9194506860c681a083ef07dc4cf43c78d7a0f1a097c17f025d12ce46a8a76879f0acc25943ab83f22fba1c3c47d0755097e1e7838680ab004402a40f394aa056c12f80f315ad19be1e7866e965b327452d48ad9bfe296a2c5c8ad0b152b3e4758d168b4b086c2d24a398f7e32022e7c5cf14a5)) (q (ReplayFast.packedGroup 6 0x1944528405586960152046c3a501190eae23583aa8b4b07842d242fd8b3a0bf2379c8db1c5915362a68a5a8dcb039c1ab819f006118061db86008dab239c59446b580223c12357c9c712ae2baa356c0e91cd9156624385588ae315c4528456997d21c343bb44ef97061a6c5a144199b22036a16ac9d51a99070e56481c2854b0afc77542a199d238fa0ecc1730929070e77084948303121c4c3869a82bb115c66c40db81b631f423180d50386036c63e846301aa05743758b0f1a1206040ae86eb11e634220c0ccc919aa33b40ec81051812301c0c086770c1e0a944ea8a53057e0b54150837085ab1d2c63e846314a635b46478c9715fa33ac66e87e315bd0a9652d87c918d9070e52a8dfb0dd62c3c0e18b111a1231f423180d514a6335c0ec81051812301c33b8a39190234243de87bb192a2f820e1ccc919aa320a0d3c74b1981057606d8c7d08c603540058a531a661ab456481d919aa04146648c0702ba329c0828c0910ae1d3c60380d103e60b1c0ae8ef1191e325c0b88ca1054a2d543f989d5034e183c33c896d0e9222743728d550d621ad471a415d820a30243d98c8081b7036c0ae80d515ea041427780d515ea0414604896d0ad2296c742415d81b604e406a8af5191e118c0828c09180e31ec2728a5b0d5e0b8406882bf02ba04e464780d515ea0414603846318f61aec21b803f17b62eb428d830f06d905767038ef10e6619dc78184d509b233dc3e88ef281b7002c16a8cc902ba332406d86eb11e634220aeca551bf61bac5878d09190620cc66b815d14b6070c52a846b0ae6384454142d599aa2b243758b0f1a1233b416a8c830832296c3e488370d0a2dc226cc8a1152d106626c86d519062d6c604810515ea106477384e518f5136637985bf106e320c0e18cdd19d634040ff8cf50f321d04604867710a237cc3e287c70faa224454b8d5916aa000415d86bb09b21c0c63c4799820a2bd420c8ee71aa231ea36aca51180e19dc0828af508323b9c63d8d950da91bce3a085bf106e2944603867712da2d240828ad314aa337463686f319d61f5c67a8d008dab2d9452a46bb806a06541a98e6485ab34246418b6b1906342416a8b2d19ba33ac6808cf51676041457a8e59109e3b0c34287d717010b56684874119062e5444e874111e60b540828def180e1aec36a42d595ea10647738c7b1a5a3304235817f0a3a0b546248798972b33746758d0118c62cec0828af508323b9c63d8d2d198211ac0bf851d0f320b525b5cd9714b52cee6848c0909a52cb659d8b2c8d27041457a44ef9812134a0e1ca5b03e616fc56981051812301c2778ee710a6118c63d8c950d2505760ae810518121efc26a415d94aa2bd4773841918f6333c528817f1706070c0ae4b6987662daa59dc197057616f40348b68965b3b9c6d18b3b15e913be52d80d103e60aec2df8c9f1d9206541e084ef165925664c3895882bb1944229840681b70aec6648d330d5a07cc7298c3d01b6034439b815d095616fc44e8d5d095616fc44e8b9518f610646f789529abb3b9c57a8def12a505767898ef118f610640828c091e29036e61e81f305762944603810515ea10646ae8ee718f6215c4ea82d902fe0abc06d80d71e12227451e8bb702ba296a54bc60b152d3c565618a5a9e273b9c4ea846315ea31ec0828c0910ae3b543b0889d136930f60f982bb1872301c0828af508323b9c63d8c3d01b6035c0de4da39b4634fc7738c7b08c52b4e57a84191dce2b4c63d4e53901a394c604810515ea03540058ac9160e335466f88f31991320e52a8cdf0f5a320a764c19116d110f60b1843c9d3b295466e880d19051b560828c0910a23b2434987c50f8e36d436a4e599b46323c7738c9714a62bf469f8cdd19d538d671a803f01a20aec21b8e3d14d938d652d88df1652188c10b4d55820a301c4538347068a3b2471a8d4309de355271aca531dce31e427788e31282254a6fdccdf14aa002c3d68b068dab03fc68c86d5152d34ce0058cd71591345e28d8d168f3334cc5c1415d82ba1e6207ec5ef01f9329e68486eb01a21ab416d89d68e47123472c46ad99ba29540058b07159220346648cd48baf36d44de41e5994e078c0f284468a630ae435644158a62175c20a4205802a00341028e788e431c8c3908e9c9817302c1ea4cd994aa294405682db12f633621dfc8df077d31260108019057621b404881f314c5293e52880d105b637ea434c9ab110520ee41d88688fff312452d448f891e293a34cca5b091a188229dc53b1a2106fe10081f30ffe29520dec6991c6906960df81bd0215021e289808680bb01740d24f1194a202b422b877d012e2e1a32cca5b0ae611ac0fc86589e1f2274471895312953c3652880d10bde1dfa6bfca5b076a35fa72cc3d30e0e3aea520c5bd1cb1064e68881931d7a2902785c30f09393c26528868b0c9a2e92783ca5b0ae637b2782c015061e1e62594c7cd165132561638a5b0402327c2df8189030a0f042778b2c940f11f42de8a068c0300540098c948bef17dc30044bd82b6133425e4e29976238a41e84f038f9e214c6f94a0783fe281a780c5c11bc93bfe51486d713e93bee0dc8a569ddf390c5898b9a9ddb0b2c41982aa990b307c60e8d570dee20aa312c7190c492046117826284db20441368a54960b38244928e0a940f0e8c5034a9194b6) (ReplayFast.packedGroup 6 0x5121d2c21b0749169645085a482e305c43e343ad875a2fb262ac469160b14b45824c49810a0f4239dcc8b0e752ed60208c2287430e84080420f841e11a45da4c4594ae0c6474348bf917e2c944614c3d8faa2a925dac20f176a101c5f74bb5841e14b45828a568b97237c6a445978b2e172a582c5091af92ab61ea83251b61119e630846689c338c427049f389420f4239dc3d30e76349221ecdf5087923a622783471cad10f6556843d1c011f666fa8b35165638041fe8ddf08b110f6474843d13e50d364d18b0506991e1660f86f91839083e1078a5b0fb2082c3c247a58e96275407c471b8e961c6a3cfcc1f183a2a3437c8a72869b1e7c3d2416d869a05b25abc5731776189a3ecc8f314a91e1652d89d31e0d05b601f851b061e05b2383c3b507722b32151c8a70545163e52880d30b1d19060ca8c79089726545da420f88962b0c46f8a5714a2101c3ec8b5700a21e146e0820f0e0e30f2107c4070e821f640b1878513c20494320820e8dcf1d0464486e6987b2ec45bf4893913a207a225cac314221e143df8407089614dc49547eb8e9632aa3ecc8f314a91c1e3a08c890dce1efc5ae84070a6e223447387eb1b551b9e4c9848d11223492320c7410f7e101c3ec85330e0e1d8c29b86410d021b9a3ecc7bf142227fc3ec891c8897294452b8a53029e101c64489911326121c28d844b013637040bf8bad1125112e246844b112237547514c159b3636b429d4be38ae626325ddc5731ca12e5615f803f1a2d21066e088408f0b1efc3c288350e961b72449c3df07a2050c449426d99ea09b46794023804600844d44b87849609342f640198032006c4d44b799b221162120ca5b0f7e09025b8cb5315a52b7e64b8ade9013295c1a3838b0d8d18de404863696d7116c4b68bce8c6f18dc1eb4b659a2227ca5afc7411c452b3e44e8524941f283c56744599b321162094cc4116a5049e528888b0252049a5abca5108a602b45be4459919e11624e6c9cd138226d24f1c45b08a634c2086c351085e2bda02bca5b0b2211f44f1402b96ae00ac02b8a51015a04325abcb5700c6012452880ad02192d6e243874f09f226c25abc1af14a62d2628d8a569677222c55e45ab991e122c21885aa93ff237c4ff40bd829202f2569c7ad15c102865288a5501422b4a58eca611bea37f23aac52d05fd07ae6508ca303d61d546634b199d3a33246764183830634da569ce370ef929165228a508b1f2944229858e8edb1ccc3b64aa793b62f247548da5092232142a94aa18bc6185a211c5f10845298e053899e8abb238c46f855c93f703445dd49e58faa2f246ab865c935f2d5c52d4937855e2adc155433594aa0cd413040e994a219dc49b404594a20114074811293532de452b49419be210f402148a582e23b9c63e46c7886e2c62359c31906a6340a2b2c32d0b36115c58e452787a226540a386c6897f29d46958bc88917323c4fd445995b6152421ecebd1b59015602a83d087072944056802c86c729440298526856322946ea40a583160ae4158409994b616543594089865a14ac04c8469097e022444580a5158602641968469097e14ac2cd8a5b0b7a082c2b2848b169102965288457009a02b41c140998692295a044c09908d21704044815514ad022604c844f014a14ac2348aa7065a2dbc0cf8e7f011208241e889e514ad026604c88d517810266052852b065a11a42c68aa71d6a166c1b18a5108ae2e1c044809707fe026421e8a5b08b2351434a8d1b10d207cc3da8a628b57310461887c6887b2944569805302190d8e2cd832d08d212fc2958aa706c602942cd8469185e059421e88df0b5602644a986791282183c4d789a90f0e07cc63245ab91be02946258b8686c7296c2d585bd04162a842b2836309162cea5a4ca5b0b562cee2de847309fd2cb6134888b1a691e6e2bd879a9653294408d8e04957b11a45544abb906e294c28589f68dbf367c36f820116fd138652a80ad16fe2af462a428189c6048c2704171850205c40308abb13b521964328626963300ec1b94afd96a62b844178af58f5a128a575c4630d261c8c63d8c0717e60b1c7784adf82e231140824ad582fe33e225fc52b097d07b60f680c119e102d62c8832d0169043e52d8591021d2b4e2f18cbe95a3178c7834a978cfe3832251ccdd1791127e2518ad1093d28ce44e8c149427237c52d85731c2115c652886910ae10416082817100c22aec69549fb8d26325c0308ee718fa34aa0e1c2c5038507663eb87df15922c440ec429f853e294a2a4cdc90a9127ce6e48cac8087372402148e99b8e32b246dcd851631233e6c28db29087324458c459999fe1662417ccff13f504e609c8cd48fe704e466b400b8272002a06ac0d519a91f7e06a8cd68faf035400540ed81da284a3eac0ed14651f1e0768cd285030a044f9472385022bd2082c10513e515a6137856883bb389c391408794f2021a0ebc1d703b91d2633c87488f8b17045b78db88f773bfc52d47b39a8638a2211c46908451e661a98be2878f3aac474425f84be0f1a3bbc843119d1cc63998847105e20b2312c7310c4906fe0ff81be8e1b29540568d7888cb2d7c52d44398b8210e21a2c15f1db9091e345824683eb07d42324327868a0c9a21fc3a3087d19461da8ad488b30b9422c414588f605122d7c7df14b50e9611c85ae8697))))) (q (q (q (ReplayFast.packedGroup 6 0x33246478aa515e2097a366c2b903e60b6c4a38d6b126d1b260f98e8b0a891b1e5148653130e151436382ad087227d20ebc3971aca2e5c0eb44e393aa261c44e89c50d9903b610684e316e230c407646c78b7e261c51486c70e8e1d343648eaf13ea1eec3e6889b11de26646b446c7930e275407c89e11142226c3dd86d70d92266c46846b3938a1cdc4dc46879b22154a33ecedb14a1190647a84fe8c1727543e687cb0fc62ef43a145d98fc22fd22cbc7491811138e569820c85f71cdc4ea884f1b2a19f464487430e521f1c38c8686822b294426d84e3070604542268a651c660bea2c7cd6307222f4c38f8a588a8b23ac5e043a196660e82283cafd15c210c4546827e86432d04190450384da2a3428144ef99923aa45858414874317242ed858e80cb36646fa87d9087a0ff45038dfd166e364c03242d98cc6316c439420d99ba339c52a8ae11bb62bf20d6c7231149066e52d88eb14521b82064ca5b1452141a032cead1ac63a7c73b8e8909dd011e2cb889d008e0afc0bf83a114b6237c0d6820d0a8a29440cd80650742296c02382bf02fe0834310848701920b6459483d5141e295a225c44b07a1165e0328af3008e05fc67c450791b21b82277cb0712e1019628383a114b629543dc8af3008e019444e85450c42237c75f8a51090e06b42ce82e11652066c4458ba309dd066e4f1819a89df05fc1708c130701019652b83a114aa165c2ec8487008e146c0bf814f00ca13ba2ecca5b0f721882283ca570742295452d8a11114e1ee40238a0f0bb2109428345d98a8a188446f8a51090e06b45e282e110362ca41ea89e30335169e52d8a290d921532283c3a114b629543dc8af3008e2eac52885070a8b296c31088df0a89141e52b8af30a0d165e52d88df05d9163e7418e6f0a8e1762023ca53008e121c234889d13aa2c5a037c6b314ad011e1d08a5b15e6011c16c88df00de06b44eb404794ae0e8452d804711be188c5088a551b3e264430e8a510f722f1440d8caf035a2274037858f13c6066a2c7caf314a20b8459483d50576263410f865e899f39dc74f84cf0b2e25e40ba85cc8a8b26444c9861c83833a9c2d34047808e295a0b1c5c1162d011e57980df00de011c16c89d6808f058c52a80650742296c0b189911326295446f87b914222f1440d898700de011c529408594a2114c0cd40658742296c6e08b1500ca0f7435d848d0daa2942032c0df175a0f442898084808f370457982bb162a15140e082bb086e037c01d86c7008e01941e8808b1b0107061ea888b092e26340a681590462087c52181c118e9151658a82bb01be0d4c5ed8c5f0cbe0f7c2a28a5082c72bcc52983a114b6284446f86211b3e080452a8bdd0c86188c0b1450781be2f6c62c42e9919a205c2f641998cfe29f20c8c68314f905ae512886082c722444ea8b1680df0e8452d8a57032a2ad446f862302c62644037859b019206b40cc861d02d629445948c79176202a443682e880df0e8452d8a5302c6295403788df0c46064463c83df1b6a31342464199832a2ad46e0881118f106461d08a5b11be28443dc8bc51322188c0b5c81b156a06b430e8bec80df0e8452d899114ae370463c83df091a0e8452d88df0c462ad450887b9178a206c6e08c790a0e30641ef8db50322065428980df08ca06640cb89cd0b1e0e8452d8dc118f22ad40378ac302d5163e4b6860b129625344a8884b16ea27aa283ca51015205ae528858f08a6125c0e4816a82c70e8452d88df1422065c52986211106367c2a68201162e16744ec8a55156a141c0b180ab0c81204605582090b36058c5d888108e4305d42e6468b90ae2e922b6c56d05851416345850480c31c84030411788ae02b408b43a187422b0c5ca88e314d60e825cac1ff1e0d249e2a38e6f1d06249c6fa8a611666357c5ca4c9181a2197a533cc5f111121767538adc9097212c42e8a669907167425c483f886e317c214461f92a220fc6bb43a195e6294417080d107420aec30d43a194a2187c38181950b5a16d42c88b450741187e5798a5105c2034430f4bed94a20cac5d18bed099a33ba1d0ca5105c2034463c832b17462fb41d04c6d9ace2502632c73719812fb60e281c9097115d6737857497cb296c5108a90972b2cdc6c98b3f9cde3a0c2a38b3e95e72f2c10748658a362192297cac914b2172429785d88aeb2bcc5f28add049215d42e64927959237f459b8ae3124d2e1e6fe8b8702ed249e59e8d93124d169e5a085a6967f2c1c49345758aea151c5834b359cee2bca584cd911085176659e8ead0b4f177c74f85a715ba05d2281c5031c2a17622e9ce130ba52c1e6828b3e95e734147474ae39c063862564ce0116692a5e7008e188017002c58347d78fae2b22162c2c51591177e7688ae28b2f3b4457941759da205d22c1ced315c50926769817483a718fc36d40618bbe04e42318c9713b601846688a4d02e6315c56d8e011c2e364c6828e8d19ce2b846cc8dad1a2237a46fe8e131ac239dc7448ea112f2074c0058ac9161e210c3628b2b166e2d042ba858304923bf22b4c00f16110ac634182b083b709cc2b441d783b6075a294c5290b2d283e0bf8b9491c31ee450741358cfe04d2363c6c714ad1f1e115823b1d750556234815484b3238454b417184b22952076c17101d9091e3e1824683eb11bc0fa4145830a) (q (ReplayFast.packedGroup 6 0x295a0d5c89d13aa1d3c4d884ed1d3206ac52b848d06da0f7c1878d42812b2b0c0328ddf17e6323c6648d0914a629d40308a5718f606b466889db15fa30246d28d911b3236b452880951bd21c8c06a8ced02e6315c39b81b5018a27547538e6f03862c2436288df12a622742818e991a5a26c44e685bf08363a0c4e3848d0a8e19fc723894b12ce25ac6fa87d9087a37f42e48b3d0bbe17340ba8add1d3e3ab434485db0882268c37d8e5a841b1d844da41b580c2275446f89531586227452884ef0572140c0da81ff0ee22d642358a770e9e13b411489b113d20f220dac061158629442778503029e0ae4325806115862944277850316ce151c6048ea717e61c8c66480d5035a34240e18ced02e62c240328ddf0d8a36946688c8f0a5e31f42d489db041a2de46cd8dad0a7637a42e981b48c97192c44e89d51d321cdc58b8a57091a34b4290867f0c661d9c621464b94ae146c55f8dc11b8917664b38dbf032212322e9c14f00c222744ea8b5b0e9e13b45618c0914a234242978a570d3631f40c281890a06323c6e08bad010e331c6c884408a5f22744ea874f1362140c74c8a57091a37046bd4503913a254c46f8545148d13be03088df158629442a38c09113a254c4ea8ea717e61c8c66480d5035a34240e18ced02e62c240328ddf0d8a36946688c8f14a631ec52b8a751d321cdc58b89db15fa364469689cd091a2a645bc8d99138e19fc3198e4712c236b44a580eb012a116c4b3896b1bd210f46fa85e70a6e37f40da83a10882268c37d8d4480c32b0c03082b903162944277806114a2105452b44ef94aa07cc28c80c51b991056156814f0a160ae40c5846912a6237c4ea889d082a17044498d3112c231342468d9f0b12280c5048a71111e0c6c252848d12d622744ea873715ca1c443b28b99198621241e9878b1166109a20ac14f0a160ae40c58dcd03fa07ec2f88c87061e1ddc6fc8e97006e2fec12a81bb0c221cdc20a44a5957e2eb473d44158f3a1e2a030cac300c10e8673783a087f7294416d80eb1a1907de6048a5117e62e7c54b8dfd1bd207dc60a439194a203ac55e8b3b176627420fbc79f082906d67418e6f14ba2b8c2978df514c20e82030ca5108d2237c44e8a570a1206d46988d1b0d2a0fec2a38e6f036a387c0328ddf17e61c8c66480d5035a33b4684817319a2294c53a8c8f18f6276c57e8b7903862c2436285451bea2b2459b8da5153236446cc8a57181236b404a843d1b262c1c44e8d1b0d2a237c698873713aa3bbc03085bd03ed0186529889d0e6e275474c81b512c212344de89c1138e237c698896b1126203c77785471cde387c0328ddf17e61c8c66480d5035a33b4684817319a229d46478c7b13b62bf45bc81c316121b142a28df515922cdc6d28a991b2236645288a57181236b404a843d1b262c1c6f48dfd1a361a5428484691d0607dc2b981ff1776185c1dd83bd18e623143958cdd08820b7c52c88ed072221ac6348e77078e01821fdca5503e60b6c056870d1a462cb21e3cd57151a2d5a0fbce6f1b263a0c7568de91bfa29441e384cf05b602b46b18d2314e506d652b850914a211a407583fb14a203ac2e0806514ae294c39b89d51bbe2fcc3918cc901aa06b46768d0902e6334453a8c8f18f6276c57e8b790a8e39bc0e18b090d8a3bbc29b8dc108a6032c6fa8ac9036a294c6048cc917e606b46688a751a12323c63d89db15fa369404a8dad1b2236620dacde91bfa2b8c2e48e83167a36441e381f305b606d42cd80ad1a1a2dbc63980bb02b607da1fdca5503e60b6c3868d0d16590f1e7418de91bfa30245288e6f1b4a33245f98cdd088229643448ead099e174c7048e0b17a621ac539892d1056140a065c73713aa3bbc44e8e9911be259c5148dbf091a26043dd8d9f0f96221443b83c70c9623dc1eb85d9123502566d280ca80cb019404a813f113a259c46b8cc10332107a0f8cdc10f65031633d8a9d15022c9468d409580ca02542c288df12a62b0c52880c514a62d3c52b40c5913a275474c8737162e295c6968df7091a0c6428e867f0fee252c2098421084a106c4b383fb018904b66848cc915fa08340768ca1194609ac0f8812c819730546888c850829025646f89531586294404a867b01d614d204ac065158629444a98585012a22742c289d51d321cdc58b8a57136a123418c899707be1fdc0a38c5f0d7902565298b4f14ad01960328ac314a1019652b830d00ca1b3452984e305b607cc186808f18e616142848469063207d429384a51ad61b9426484c711161cac49b8b2d012a16dc06587b480cb29545038caf00c911065f989db19ba33245e48a551b4a2a9c13688130bda1244220825309dd019666e8a57021a254c46f830d011e387c5f98723199203540d68d09038633b40b98b091b4a33446478e6f0b0a14242a3846906322d3c50f8527094a294c63d86e5111629d44ed827f1aae2bf45e48a9918da3aa429a8c150cf230243438deb1b2215147418064899f39bc2a384ce8e932fcc3a48bc8873f1a1474c8701170104361cf85c10219097e6648bf3035a3344673825f04de09c455c87c684bf33240d68cd119ce323c4ed865d13ca097a3e3ca011879097e12f8b0b1549191e6d28d91035a33446738ae11b3236b46478d110c8e3214218474997521f544f2827114011ca651389768e3f) (ReplayFast.packedGroup 6 0x16740e68065141a01844ff859d14aa1d2c4ea840703ce01940308005080e295450689ff0b3a181c3a589d50e0e02b4229872702ca1e341718e4b141a27fc2ce89d507ce0cbc45f41e783e608820e6ca5102f219dc4298c010c0a180c0b2870708b602bc0f98c3b04b5031e063853e816f29542cd80ad08a638ac0e685550f462c0a032c061000a181c129824b049a1d2c4ea80b714a205e433b88531cd230043748edf0c06390c1648165015e294c2e2814f05963bec03287d10f9e14fc32d845d1309019652a8065052205c20d5ca0313fd02de52a8061000a1694303874b13aa101c056845303561f443e787010e86224400089bd0a3a02dc100800305be0c0452b40b79c861e2c5c58b8d14a61eac19780b714de295c0fa81b3006e2bba0d5c061080e27543a5800514aa0194229860703e601a41108a5503e602b44298829103a351437c85c505921e340b28727161a2d42032c59d0b2a2602002c061000a0a4c00280610e9627544e78061000a01946448d9514a6053c3e4884f0e9620b44c989d5080e06ac146860f1cd21b5444881e713690a36030800500ca06ac2038453191236543a589d514a62d240a787c9109e20b41658993090e01a426f86110c1a12346358633111a18a4057810b051a0a4414f8a3507ae254c1a0852114ad0a4e3e48987141a27fc511884f130e1d2c4a9889d05261dac36e89bf10620cc2290c5891cf5137e030874b13aa32246ca8a531692213c4c98487080e1e1c0b284a500c21d2c4ea884f0f16101c29b8c891b2a294c0a787c9105a20e441889b5074e079c47384650c52200c39f44a594a6224452b83df1b8201e457d8d4312fd11866a184a483cf1d2c5298b490596322424683dd0ef2295c2a789f70302370403c898303ce0614143c08707a906ae3a589d5191236545298b49029e1f24427882d0596264c20389ab031628d455d8779091a31ac319862907ae295c0868dc1094a254c498406580c20a1c00280610f92101c29b89811446213c3a589d508c20b2c4188825106e20e4529814f1692062c0d885ff0356137c306852111be0192290c78f0e321fc459044df8f92213c3a589d50f0e1c643f8888d0e8911860308005109e1f243a586dc870f2d8c44d87c90e961c643f88743191622320d5c00111ca093c2528a56800b00145288ac2800b2954030874b080e00144c381ab00c2209c030800508c201840028387080e345452a44618e96275435441ab88c21f443e78743035634545294461880e1d2c4c38a0d14aa27544ff859d03e608821c3ca0d130e27fc2ce885510a6101c3a58a5514a620dc4ac84df03e6237c41489f9196e2b341c3813715fe21ec510895b07ae1c4437984610e1206aa002ca57000a018452a874b13aa101c0f9840394aa166c110c0eb14aa114c0568403044100160308827000a14bc290814f0a360604030885305be14a4203452f80c20014143452994aa07cc2cd83fb12f6272a290c0611912264c2438a531926123463586330db62954030885303e602bc6bc84070e960fec596851d1a5913be4458ca4880705944cf878686631a1446f8bae8603142452a8469165a1782032c953113a1dac1d38bae800b295c0308bcb080e03ac52a80ad08a6267c19889531a2a294c41b82db03e61d2c4ea868515860fec0028a5507f628bc075835111be142468a8a5305b607cc4ea8827108e0c0452a819f033a0192180c301090e13fc6e78d350e190c0644e892b16be280c20140058dba1e1c3c5839f06221f443e781651322175c659875f000a0c02201ca09175d0b664ea87371ddd098e056899f03731fd43f786a6812b29441eb857d0c9219ec6ba86fe80f307ec0fe8dc115f60f42030c06100f202544ea89870d66294c28181b911b2286c3638b890f9a1f2c6388c4e8373018409f809595860254030807914a20ab446f82ec836b114429441ab930e22444e28ae4812b01842718a5280f3295403c82db1586294203cc09500c206ac52a807917fa1d3c66041ab80f2025452a8d15158629420a0c9870d6503c62e0819f01e21caa04ac06109c6294a03cca5500c2237c4a984e31586140c29a8a5314a21a540c5851880c32b0c030406594a20b6c0f9859b08a6396c1fd80ad0a2601e44b1886d04c6056c52f40619812294404a814f057206d403080c517e61c8c66480d5035a3424676817300ca377c6d28cd1191e140c2df85b30b72104c2108425083608a40d58c7d13b604b454c8b79033616a46cd8dad0a7606e43a787470e9a050452b41b980ca377c6f48061036a025415c814f0a06104c21281ab0a8e16e42d985bf113a27547538e6f17e61c8c66480d5035a34240e18ced02e62c243628b4913623a0c2208df5087a2b246fe85c9167a177c2e6817515ba3a7c75686890bb6174c0f281b68283140c4a988df029e0ae428d8abf03720b642438441091a0f7c31985e71b820f4447d83ef175a050420142d99b3e0b642c482011cf5110644e85d88337031428184130842109420d822914a216fc44e814f0572275428c802b0e9e13b45ad860b14ae07cc4a988df029e0ae434d8b2d1d662f4431f858911f6066c1e48a0b17cd06ae44e895313aa1cdc74c8b170356295c696848d0a421d9c33f87fc8453294444e814f0572275452a85190e9e13b45ad81ab005629540f9870d165a))) (q (q (ReplayFast.packedGroup 6 0x7f4043838503ee189a128c8df13562584626848c84430d2452a82db03e6312c2cd80ad12f61c94180838503ef01343c941f594aa01ac044800483cf067c5b78c7308ee0c9a065c475019507360358a53000a11a428586ef186d058622a832d1365032e187835a80d701ac0b0406d8cd6296a035c06b00da194c0e6406b80d60664036408188d607fc2b9814f05720202035ca57019607fc2b98a5305722d6435a81e500d6185a0f2ca53029e0ae428d8460819707340f280cb00d907960e68a5700da294c0a788eb0a36001401781d7057203ec6e6874f13aa227422089b083af06fc2c48178839b073403681998e6e275444e89671d32066426b41cd80da294c0e68ac314aa1b2452841cd979601b20dbca5505b607cc00f802113f22abc19a417983fa2eb44ca8f0a82c3296c23581ff160104862c28b4e818f1b54205408181022192036c06d08e101e638e88e3125d01b6561800510e6264444e8bb713aa254c28188df0a6e03a40368e990e6e273424686d71a5a19fc7238465138e252c1b08baf117625ac38888490f1501b6002889d176e140c0158bf30e46332406a81ad19da14dc07480fb1a1205cc0e18c0914a2294c03685a90572236c6cd88cf128201e43a78dcd022a295a03cc0050a0614dc07d8a5313aa2d2443985030a6e22745db8df51d4e295c6c888e91b8201e451f8ddf15661adc29d854905be0f7c21e8de9091a37f430686830bee031c1d0411594a6146c03c402b94a2115c196892305b602b41db802a81f7237c4a9889d13aa1d2c3428d2d129622ec42787c915ae1e2c232883110720e9c40140e994a2115c1968a5503e6166c49182db015a0edc1b1889481871f2417d406d999230245298cdd191e2fcc63e89db036e29440d68cd119ce295455281cd10261e1438f402b8b360cb42278d0d1e220d8c1bf888b1d6e26540b084c4800b33245f981ad19a21c8c06a8ced191e36940028a5b02f234240ff81c302e62c240f385bf0b7a16d42d68e1f1d4e254c44e86b912c2294460480971bea00ac6328cc114a631f43a787470e9a107c15c89db1a3235a413a8ccd01d21a5428e89bf138634c444989e31d0622a454c8c6d0a32295c6c8896b1b76295466e8dc30fb236644078c15092210f46f586891bfa1774036859118fa37d46648d630cea0c845518a591bbe15dc74883a30c32030c6638ac7151a117a015c00514b615cc737817903ce16fc4a985bd113a1ae46048a511d4e387c5f98723199203540d68d09038633b40b98b091b4a33446478df508d6159c6ef86c50056337467380fb17a62f7c663850716f22b244938b371bd22cfc52b8d93131a07dc5d38c7b04da191a07dccc917e606b4668802b19ba339c0bc800514b6079c2de85bf113a3a0c39180d51a12070c67681731612159c6ef86c51bea39bc4a986b9181229447538e1f0b5a16d459581f5166e375c59f8d93173e295c6c881aa80db0794560806c812f23545e0402b82f2001452d81e70b7a16fc44e857303fe3c1c4718e8317e61c8c66480d5035a34240e18ced02e62c242b38ddf0d8a1dbc34a89530d7229444f1859108d637d47378c091d4e387c2d685b51b4a334464782db0056396c1c18a750e6e295c6c88d2d131a315c28e8c2916ae2cb45958d570242025c53b8b370862075c63d8b3f15fa2b6c0fb8d92805733240d68cd11a12294c6478c7d13b603a452d81ff0ae62a7c15c8a5113aa165407d8265022a296c2ca8a53029e0ae42b98e0903ca30a4223802b0a2a0f646f18b5b0ac1045608a8ddf07462a6c04786bf16b6039c28c41159cde37d46d28723199203540d68ced02e62a640e18b0918da2de45648b3714b607fc2b98a9f04d209ac52880ad05b61eb415c8c0903ea2e7c66f8d9304a23ab40a28b410b0617341248add14ae3a7c35a8d6b022907d6737872301aa06b40e18ced02e62c243628b2b166e36946688ce715c22de45cf8d931d5a15d45a08e770b06358c2e68dfd049237a456e8e9f182a3a5426d8ea909ba1b020f3c00508e107366648c7d14a6323c5f989db0e9206b46688ce7154a318c12f41b7979230c43a441ab9b4a05cc62b8b7915b62b841368c6882f3001452d89d303fe3c1a076ccfd15ea1662074cc0915fa03b460f8c1d1aae1bdc32e40c7862221aa032c6851701018660a8de8800b01844ea874b000a093412986070b4a019442787c90f0e1e2c38c87a918d6031c03080050b4a01943a589d50c0e213c3c3871918d60b6452982b90f161eac0018293029e2d240db818b052e137c0a782b90f92093c1c3808114ae30b42358864818f294407486770e522a3c17789650c0617943f881aa80cb018400285a504a609343a589d5080e0194243899113261c040bc8061000a169403289910e023224246888d015e295430380030e9627540e68061000a1694032848d07be29543a589d5018d0736721878714a605940f982db029e2d24130818114ad05e6528817910a6300426a854102ca294c5c68b490949031e30384070b361c9c0b2875317361e3452987ab0572053c5a481af036e009c52b80b79b820f42032c061000a1694303800304961d2c4ea840700ca28340e682010fa21f3c380889118d6235c43c8cb1065e02dc528867710a6180c0638984839b01945068a55000a000c129824d00c21d2c4ea840713fe) (ReplayFast.packedGroup 6 0x294c08a80768257071441e8a5b142218f44a98ac311be3afc5e689010682150c36182c1075e0c0c43f812b06ee0bac17841c594b6261c46f89ae82572944025812a833302b475b40e981d229420bdc34d149621243c741798cf61a1442d416f9bea0ff45cf413394b6261c4fa413194aa114c16d83fb12f6302a091ca5b0c4a169a00cc0230031042e19283f70ee61552072ca5b04a21882071ce830a8e2cf4267409f8cf619e46f0409b8b2202a41f94095849609c404a40879a260f4a035c6310da500f603485a2805700b452d81ff005a296c2b9802b08d616445738ded077605d44718a51162a16b42da82e11ad6096c44e805113c604045d08ce107c60662016c02d158500de52982b9029e09546e081150a26027c1e8402d80562944270803d005600dc52b8a51005a0484203809b132a11b42378a7908d22bb42358487029e1f244c0859d1452288c51380a908a6144c4b183e7096a01ac528840708a6144c1f78a7f02de258c0cd874105c2278425d8a5f138e27043b0817b03a21bec13b8279026204cc207840d124a2e64422883a807b295c01b851b0056053c0168a51080e026c34d803d00d7370433681d5162a0454143403d805a00ac52b8a51080e2c1429b84e10f921d04342895311be227405a891d08ca27344228bae806f00b4529802b14a21a146ca84e0805b294452b802b05c200b415c817f006e31d40fd81fd108100de0158a5714a200b404382b902fe053c28d87a705c2254c46f85350cf619fc1f5807714aa085c01e8179006e01440dd8d27114e278c03584ef1685021e15c82e10de2216c062402d805a021c210841b00562c540628a5105c2295c6e084e10246121c220819b01ca0f4407181f503922eb40854123805a021c529889d13aa058a085cc7514a218044e8888b03d503964c88a5107ba014424686d7174202bc12c402d810e00ac28184f7032e295c0158087018a237c44e8a5113c607144b082170dbe140c28484e1007a313452982e1131a075c1118a5700562944270889d12c2085c04380c511be278c0e2803d131a1b7c58a8c4d1a36294c17085090b6e075c0f2898d14a2142415e82b305c202a4072810b005a189c0918b9703962b620f2c1e507a1088e32f8bad03cb1b940288ce10c4d075e284830f067e075a0e2c5bd0a05021e015822914ae227404341a5875210bc214408794a21dd40ca80eb162a0b840f284531b82144c28e8c79175a021c4fe80a913a2038c20e888b046e08cc11181a5038a126c5218822845300ac528889d1a3619ec60185028033006413e8d648443051c0fd8a8883eb07f400a800d14a203ac58a82e108a627440718601010e222c0f5865f038a199a0f5c233046e127a0f2cdc114a203ac58a82e10eea06540c68c2718f2144c5d68539090e2744300809f083a125c11b823318ed075e00086d707a60b9c38c8704833729440518d3914fd06660938818825b19546b740fb8a122cea05aca090d5d01fe6e98d8c80f737f400c817680ef0ae4778406b80fe044c03d8077047d00f62c488df1b3d00ae0158a5b0ae604b40ba806b14ae00ac09680fb14b615cc0028a51007a2ba46f6403d92a6296c35a851b0ae6020415c802f13aa025c44e803d016a37b412d81e51a86238c0a28d0f0e6e25240b281ef11761e320baca5b12da19446f6412d83fe296a07dc06b0056296c2b980fb158a19e44b68f0f1bd903ee0158a5b0ae603ec0ff8a5b13a637b207dcc0914a236445f987231992088406a81ad19da2c3c5298a75191e31ec4ed8cd116a603b4421802b14b611ac035800514ae0e347378d090b7e16f457e87371c3e3a9c6cc8d2d119e14746f883c71ab628fc68880970fb210f459b8d93167d03a6073836280572b0c035800503ea066428180c50b7e00ac07d80e88057001403581f50332140c2df85b30b7203146048c8f033631f46958a5714a6146c0a7834714a237d4753838d1b222fcc3918cc9044203540d68ced161e33447378d09025a05cc6cc88db119e25043ec85470056048466e85a91bbe28fc688843d1bd217246fe8e83167a177c43984130b9a0604322817504fe2b7474f8ead0d12176c0f58e088337001403581f50332140c2df80c501d21cdc4ea8873113a237c4a98e991a5a26444e6848d0dae271c33f846503ee252a0cccbcb03ea295c035819914a604840cd844103ad066e0cd8a54833307d40cc41d7800a29442a2845514ae0d1c475806b03ea075c0fa819883af294c0a7851b005e075c529851b13aa16fc52880eb0826227411489b11b3e1d3c2904217932612343418216844303543eb41eb94e607ac3c2855283eb01ac11085bd14ae00142e08ab7053a1a140448a551b2a07d42c48de704a2367a110c06b0b82294452b800504a216f46f382211b3e280c5048251082a094c5294261829e389212fcbe90f15096e5688a5a83eb1edc52941e78e9e1d2c28c41cd814e1eca095c12b020101ae0e6806b14b607fc2d741cd94ae001403581cd03fe15cc0aa819d033e2a820e6c1cd03ea079c46f800500d609446cf8a031412094e39b889d13aa1dac69889c103ef200c45d88490f2d079e52b8ac3000a01ac46f835f14a2254c0aa819f033a14240f38dc116de07dc0fe8601010e2bdc2c4858108560f241c841f788d2263422a819f033a14241af81e71b82)) (q (ReplayFast.packedGroup 6 0x294c165887b138a1c3a058c0b114a6079c660802a8163271439b89e08143009c52d88d914d62942034ca5b14221ee4064402f94b6009c46c8623005e08e40f2402f80d227540178a530e6e009c6c38a5501420b6c0758a5b11b2188c0e28a57112202c40868a5b004e2364311802f00d222446c38a55014211a407980e4821b1d0c6fb8dd9091a14741ee8d0d1b822ec4596870c81cb295c28483510b822754529873701d6284446c89531d0207941cc8639190e00040728c730822298a079c10d14ad02c67728885010d0286013802f00d2294c52d88d90c4629442e184d911220f4c4428ee480d3009c52d88d9142218f403480a10f86029c37040a1804e361c0178a55026a294c0e682db08aa03ac52b834714ae296c01388d91d021cdc6c38a550c46284474c81db0d321234295850908d208042d080b1014203cc19141db91b21d0c4c881e4839b009c52d88d90c46170c2594069804e00bc529813501d6296c6c38a5514ae115403481cd11b2188c0ed823903c9076e39b8a57063210bc1a380c30e85073652d88d90c46170c2594135804e296c46c862314a2170c259402f804e296c46c8623005e26440f240bf92aa23fa038c6710dc100be05f80eb005e009c6c38a5514b623643118a1114ae234432182010872224474589d500e231c4000888509a2106c4cf8799039902fe0138a5b11b2188c52885c30965029e3e18135121a32e2017c0271b0e29540ed8a57005e029c1ef81f0814f009c0538a5b11b2188c2468891017d07964a98967113a06465e6894a817f259c0c840a7804e361c52a81db05b603ac52d88d9142223442d082011d16029c52d88d90c86188c25940a78142295452b802f068e146c740841308420ca43d98375014e02fc1c241db804e296c46c862314a2170c25941c5804e259c52d88d90c46071446b8bcd14f9071652d8987110506de755852482c3264c4c885c31b6a021e2e1808680d311a41a385c10a1230d40cf806881cb360c1ba85cf01c904f639b883d14ae0c6421783510a1226944a18d8303b603962ea869c8187264439b8e99091a389c09a80af16fa0df44a183750a3a34b2035c94f173101a61a385c102aa06740d2402d9dde1cbc1eb402794b60394281806b14a6296c0f2802d01ca009c51c8a5108a6295c41a820f0f7e1d2c0618a550b3602b403483fb11be267c0928b4b1b561b9c644888d105a215417e853303e606dc0a8897b0e1a08c463b413185b603a4098402794b60394281813d00d6296c52989d503ca00b439b863d02c2295416d80ad1cd603ac2298a571b8213840f984030e1a08bc113860116da31d475b8c5f0b6616e4013802904ce29141b986cb0d9e257c361416194b603940358a5303ca00b4114899313221ee40b08a5b11bd058623287b90e6e28444a9889d0d5e34b45e689cd170a2ebc3b188050a6504f652d8ac314a101ae52d81e5005a04f451c8a51029e01ac52a8a570a360b6c46f8125030214a209ec1e500d6296c016816114b62b0c528406b83ca296c01688f300d504ae196802f13e501ae0358a5b044603ac22981e5005a295c28d8dc1142218f409082b9029e045457d81f5030204ac0e283df1a861adc1e8813d0ff6254c2108a0b1201071652d81e5005a2844111806b14ae04840fa812b0f721b840a7851b0302264424381c505722754246841f0c1a1fa452b851b130600b4508863d12a63a04158834110ce0c7c0d7412b94b6237a035ca5b01ca0794016822904461ee452b8a110242237c370806b14b603940f2802d0452264c4c880eb0f720b84095406b80d608ca11bc79d0fd101ae41e873712a634b43b4806a8467264c39b89d5091a224430681d71bb108a639b8a5b1422367c31288e70e85088e5288ac314b507ae44d88a1109e1c2c2c5800483cb296c072813e83ab239c321416194aa0b6c056859b01d6114c28c81f303121c3444a822f0c0104c62298a55015a0b6c73589b281cb07540728a5b044607540728a5b14ae114c2e0835111be254c09881d514b6079452a80ad05b639ac0b08ac301d104c60f58a550b3602b40e5863d1422304448080090dfa14242348dc109fe067c5b78bb1158604c2111c25111be254c0fa8a550b3602b416d81f30e1a25ec04481cb1586227429a863d142234c44f1867b1202348c72d86fd0aa107d652d88df195e367c508802c83d7296c46f81f512a6296c46f8c1103d507d6176802a83d7296c3dc8a5706a2170431084690c4626446e08c87179a062c6398e2114a60f7c72041e583aa03940f2832d14ae0d442e0895314b6237c5088c110f722f142348dc1190e2dbc2508c7283cb32bc01541d594b62b0c528410b8692397a072c1e514ae296c08681eb005a296c46f886901ca094468d89e304021ee42a6867b0e1a29542ce8565015a0b6c4bd810b03a907ae0f281eb14b6283446f8987195e1b7c52a8565000907ae52b81e5021a296c50688df130e32bc4348623188e295432189e3189a0f4c2ce80ad0aaa21e4197842683cb29445618a5a83af1d843f441d5913a27542aa899f065e22f436c8d230aa204420acc01f003605643aa41d194aa3b1c0e587bf1901072e52a800503e63a6a0e4c5c1061a0cb42958acb0cad061e528867910ae27544b684a91e1232a476c8a310d5630820afc48102be07ec0c341c581d6) (ReplayFast.packedGroup 6 0x1dc015883d0c7a009c2b9846b00d607fc0178a570b2214dc23886170bd215744a9889d1a361ee40728e8107760ef41a08d4705b2140c31b81510885012e03b802b0c7a009c0ff8005005e16fc2de8953113a012c4ea87370a0634b44e68f0711c635cc449896b00a223b43978849173215ac1e2890080a3377c0358d0917e61c8c02581ad0fbe1f5c01385bd000a364437585bf12a6227435c8c0900ee295c23587371a5a14741e385ab149a05cc42186c500ca07fc2818f070ede1a5447189e3077a0eec53a8c8f1bea3a9c70f8573131a00ac7378c69174e2cac59b8b3f1b262e7c22c8adb0f4219bc62b82db179e31ec6d280530f65012e013806b0b7e254c44e86b912c201942c885b50b5a16f403b8a5708d615cc4c6802b000a00bc170881b00a2237c10b80b5018a155c3dc889313c62c5c0cd880b07aa14cc025815101260402028cb1505c2009c2b9846b005607fc52b825b1e0e039c028819511c6040430d89e3046a3384049c127093d01de013800500ee138c2384077913a27142df85bd12c201dc17388dd131234c466688b1137501de44e8961079a17e444e8961138a26d44f083cd13161a0c21988b7128901ae035802f000a1a146ca406b800a1d04017802700d6227447986851dd200ac07f876f03fe258446e807701f2393445b80f280ef16f439c406b804e07fc2df846b115d00160138a5300d600ac049809b055a04fc5298077004e07fc2c88a57076a16fc27282d109060014242812a80ef009c44e895303fe294c156802b12c202c452b8027113a294c15c81ff055a164403b817d0cda05fc0bc80e701c235ac3c4876f168a00045d1832b07e20a6c04f40b1800a330420f8e2f11ba333445a8d72813f107c696409b80d600ac013809b0b7a069a04dc027113a1a143b781ff013e01ac015859114a600bc19d809b09061ce42428961025e03aa04fc06b005600bc46f87c9080e326c035840714a6026e015802714ae139444e80050f4a11f40854093804e024c2df8096812701ac0158a53005e009c5e580b103fe027c03b853111aa120c00281850312350c2f180a90136248443e406b804e294c01780f100d6009c07885bf012d01ae47982ad0b7e22744b0809300d6287446e88628127295c013895314a60ae40ff863d0b22354c2358573029e146c18d8315093e2bec697825b1e0e06140a288e3012612c448189e3016503c6013859114a600bc078863d14a600bc013810d11ae28745e580b103fe14c440a88e11972120c0c281891a86248448589d50e16178c04d8aaa821b294c0138a571aa60c6c697847081e307fc15c80f111e60ab46e681850312178c09f833b0abe2d1411e89fc81e3009c0ff859114ae354c23584710aba3a02075c1eb0f49027e15c80b10056237c2a28a0d110e0ec44ce874f198101e641a8c890fd501b639b8e990e8609d41e98337181d01ae4ea841f147900be0138a5500d600bc1058b7f00da16f42df850312a60b6c0568e6b0e1a164c44e807911c6196203cc5bf14aa02b410582db0a6a35cc4f186951a462dac43785e300a600a400282270c3501b60358a55005e0b6c0568e6b004e082c2c9870d113a01e452b802711be29542c9820b13f2254c05682db113a2b0c036813714a6140c68d8d3109c61a54691830080f3120c5b68227044a072c6bf856300f203a42f1406d8416199404f853480d7009c03585bf012d01ae52a80eb14aa00bc013820b00da01ac01582db01620aac1658cb70da20634469859301e229540178027041601b4035802b09c6294a078c95311aa2bfc2c48d7e81d715143c8406d804e019403640b181d619ec44e87ec80db2954036802f14aa009c10582db0a8a03ac15582270e1901ae5b3806a814f20f44a980b080d7227404f87ec80cb16fc04b402f94aa009c01789d30b7e101c32c402f94aa009c0fc89d50e9600bc0138a55076a0eaa017c407113a274c30986151bed009e52d8027005e23ac5e0402f94b6009c032802b00d6029c46c8d89005e2b343e787d1141a244c487891916061a3467d40a794b601940158027005e23644c38acd0f9e1f440538a5b004e2364032802b159a28340178da914aa261c3e887cf0e9634543a140a794a62714078406b805e01ac3a58065198200aa035c0a700ca001403584e114b600bc03580a703a22942079ceab0e75029e03580a681e3224457240a794aa072452b406b80ca00ac017802714b623ac5984065805e296c013806511b2188c5488125191201aa038c907121222f2035ca110c7a23644a98cb9014e241c70e4065804e00bc120806514a6048452b4065804e296c567802f14b61efc03288550d0a1cc401380f114aa1d2c51c8071005e296c3df806510aa1a14398802711d61d2c4688a05113a259c3b5806b1295030e42f8a5a80e3296c475889d12ce324c4a5848d129e255c315807113aa227452b842f06320d644a1813d06f2030a038c9cd0ea201c2078ca5b106a1fac3408c89024503963dc880717ad0326288847f10e102c631e850f0bfa17ea050cc7302a900be0138a5b0a8a00bc050800514b600ac01388d905da261c46b8a5515aa294c4e280b118aa295a058c9e10e7a0792050ca5b005e00ac506802711b20bb44c38a55014203ac05882db08aa03ac0df8a57068e170468a8897126e03c471781a512a6)))) (q (q (q (ReplayFast.packedGroup 6 0x1ee452b81c994aa13d427c800b008e05a45288ecd0db2215c1eb832f16aa1bb40b28c828363295c0aec59b00162dbc27a84fd09f2067c02389d50e6e037c21b8169184a10a4528815d08a21b64197830b1d6a163425c8bb1056e059415582df16a904963df8b7319d204920d3ca510c1e069449a82f682f339f40aa4169886e0d4408e415d8e6629442b88691113e226476b412b86be1f1208ec5c116de2bda02fc315064a017a005c00b080e002c281811d14ae04ac08680f28257294400588df113a24ba08ec00b0a06002c08e82510016237c5088a511b3e30e452a407b837e093403d40eb9d06151c075411d801625b446f8dbc822f085c4a987f6811b02340d3408f811e149a087c8570fea1a9a055c0ab0b0d03ce2de8e610e0631ca015ca5318f612fa005c117001600ac0f086910476043c52b8a5307c2146c079402b94ae00ac5298b2f0a3603ca015c00b022e1a445b987bd1b6a00aa08bca5714b6045c528889d0016047438d851d0e96330423580ad05b603440958685001504ae07f845b1a46332c5ab411d94a2045c52d820b0b7a185424183bd1481045e52a88f3001503e622285170b5a15b2079c0f314b5002e629800a814f19e465486b11db1027639b88ed05762e72015c6791a263462005c00b14a602740158a1d0e6e2714053400b813a1cb4005802b17de294406882bf14b6295416d861b0e9e330204ec09d14a62fbc632802a8173034407c409d94ae146c01f82bf013a296c0058a550b2a00ac5f7889d12da319466080ff0e9e1d343a38c19036209d4666849909261224197805e813b296c005802b17de294404e8c6514a5027652a82db01a20afc30d874f1981025e69480b904ad00ae04b8a5b001629541058595013a19e44a98a5b113a25b4334802b11c628b207cc2db022d039e44e8150813b296c0058a5504162fbc684804714a230240688b0d05b622744ea809d02ba0afc30d874f017206244d88df712c204aa04ec2bb17de011c52b8a5b001602744ea889d1b4a34246478c0901f2122c58881730d26076452a8595041629444bd80ad05b62c340688df51cde377c628861b0b6a16b43a780b9136237dc4b0812b005238e43bf8f0d1d0626a408e811b05022f7c073415d99be29540aa8ad2825718f44a98a5b14aa165452880ad04160b6c12e80d10bc622b466c858913c61e2446e86830d4a2f3418283090bd5027652a8595041629444bd80ad05b62c34068845702ba1df409585ef08f602e404e81690a96127a095ca5114aa165410580e90bc60572073ce1f164e2de407340f383fe03ca005c00b14a6295c28d8b2f14b611c456280f395f6096a073c0e7173e04aa078c495005901ce08d8072805b387c46d89c9166e2cf407885cd049203cc7568d9316f22e7a005c00b17de1cdc44e8471139a00b209ec48b1812254c35c402d94b62b1402389d5113a014439b8f0711c6254c31e8d73013e285c4808341078a24a401640658dea20ea005cbef008e1cdc44e89d502f2002c16d80d1008e2fbc39b89d5113a296c52b80ad00ca37dc6328d2d1362147409e8a131ae6278c6918db716ad05e6528885709521b64766896d0c1e05fc46082dd18320ce458b413d93aa12a431a86d9067204f2032c4ab0017296c2388065008e2fbc2388c650a8e36946848c8f0e6e05e43f98e9d02e6364462b8d2d0a3a39bc52d8ac5113a2754235880d19ba002c24a8b091d06377c52b8e1f1bea3c1c5dd88e3103e07244e48b37167a03c42e6824901e63ab46c98b9f15b636ec634872f063a22ac6b941c985b21cdc4d1886b10b22fd20e2cdf51bbe387c5bc8bd901ce01ec095cb37025505e64ea817880f737d46ef8b9f152e01ec539407380760e2c03940a791aa029a0e1c5f114d904361a7810c82bb2944068815d14a106fe6ef845917b2377c5cf8a97170e21aa094cd2b025106b64b68663127e32642b741a798e60a9a0d2ca5112da20020c9ca53057e08741168dc482ff215c5fa417d987229420bcc597091505b6424871482d737d41fe8a8682ab122c6478a5318f629d469589a682a3034434a8d1d14a105166af8b1d15c504f660c8be0826f14344a48e1b08b6332a09ac2b903163732097cc730f01031e6d28a99018d048e4a988df0a6901866ef80611bfa048a07cc0f90fe504a60948ad3094620ba05bcb15016d048e6ef812281d30b6c07440c79b4a031c6c88bd882572cf46c98ead01e203cc12485cc824f075452d40c588f20eec1934043818a393c02140eb9d5a2c1c0754123824e09bc09140619b4a0182075c0eb01e61c82093cddf1ac62f1c091cda50b1d048613a892e821f214c4108b5c8007000c61440b185be214c55940279b2202c2002c027000a2b0c5284027804e11c2076c12901d9009e01385bf000a294433c89531db104361dd830a8217005c0c2856881f3122c3498ade81e73a7c42e40f19d4e160a075cea70bbd010e0218ac881cf1b1456440e19be22caa063c043165503160218b328167310452640b1832637aa04fc8b903ed026e0638a5a8127213c69d40778d162942035c2071a79014e4ba816a80a3271c30f404b82da295a017c17303862c22015c5bf01fd00160138005005607fc21f402b8056009c2de85bf0a8a21cc4c8899313e22f3429a89528057009c0ff800508d6043a002c04b000a) (ReplayFast.packedGroup 6 0x10944b3889d1a5a28cc6fb851d065e12f40a98e7e810f0b544e682d71196015a041c737041a1e2a038c00b005216fc52d8a5706321cdc28d81a9113a0d544c88993010d010600580290b8216fc0614029801600a4020821114ad00a652d80410052002c52b834711be146c74081a88083002c29b804080b710dc1a88af68083016c479804080cb05ec589817b069a1c5c3c5860710d5016e014800b14ae016c025851b00ca1cdc3a7819280cb295c014851b14b6002c46f806506a63a040d440658082002c52b802900ca01c402d804b14b6011c4ea8083011200a415f800b01be024c74b81891759022644e8df70a3618f43dc8dc514b63afc2ce88df08a628444ea81851a86144c1ef80a90d320fb41c4860d1c8a22fc499834311f624b44ef408394ae00a40058a5b0b8e237c740405b80520afc52b807100b61cdc3a7837080b7296c020804714a2215c0058a1114a2237c4b6805a80e3019452d8a57005201c4439813f090e30fa038c02914ae00fc005843706a232f2032cd87008329540f98a5500520afc00580df0082020c032800b01be011c5bb8a5513aa30040b2807100ca011c4ea800b01be2ddc44e8570810729445428453030a0624289859b19b101c616d85f480cb002c06f889d008e2ddc52a8a5b00520afc1528e8b05560b7c03280470016037c0148a5b14aa2ddc74589d50082227415282bf0556294416f8b550c1e0c444b6808317fe230464e833d000201c2032ca1100c901c64d889930a81019652889d51bee25b41df805a8083002c06f8b770052295415f804114a2314454280650016062c52d80471222295416d89d507be0eb450888d90c7a2f945488b4d1c9229a4450860d0b3e071c0388787066624044ae836880cb012c50c404194ae296c51c800b01be295401482a51d16011c00580df0052296c5bb89d50c1e02c418880410a3600fc21b8ed512e601944ea860f16ee02c418889730546025473140659422236431e86e100ca02fc58188a706362c8c1b5839d136a052c07740658be6243414a405b8c1e275444e81a71cc501064ea87c10f860bcc4488434805300a4020804714a61db439b817f0016037c02d8a5b14a2275452b809d0426085462f8cda80b700a40208a5301c901060208a550132002a020ca5500ca002c46f805b0052294c39b800b01be082c52b879513aa33147768c8d0082143c28e84371d020db2037c5c309650196529883d14aa294c032800b113a1cdc4ea89b50a3a295c02d88df005210dc64680411d020db2032ca5714aa022400580df14a600a43ca873702ba2754662819d0a1e269471d81f31a5100a60328029008e294c39b800b14ae084452d88df00a21ee45088d9f0c4611944c8806f1382268404f8953032101be52b8a530052002c06f8437068e36e41db83b301421cdc69640658052002c06f8a57086e08441a38db90772188c032806f012f025c52b821114b62274439896d132230644a9894a812f2954196813114a101be00580df0052295c1a384371b720edc1d980a080cb002c0148a57042229542cd806f00ca294c0148a550b36002c52b821114b60584037406591060192037c00b01be0d1c21b8db907ca084452d83b707660ee452a8a51145603a416d8dab0a262ec404b406592d219e453e4029805214dc00540298052011c4ea8c8f14a631ec2318ee70fe61cdc52d81a1101a3bbc0dc8a571b2210640328a5b14a606e452b800b0e6e2754014889d136e26d428e8dc100de023c00589d50e6e22744da851d00de29440d8891e80cb377c6c3886b1bea072c5288c09178605e467e8b1b1392296c6c3800b008e295c39b89d5027e39bc6fa8eef10d6377c6c887b9101a369446f889d1362188c6fb8991038234245708bd9037e172403285db1bfa05dc634898d043e37920e5c04713aa12a442b80588373002c0dc835114ad06e60148a5b11be11a452b850909fe3a0400440c3808e296c52a80c300b906860148a550c9e29445618a5a833b0b2c41982a880cb3a0c7378547033900a601485370015015e0058a57086e26c402d850513262ed41b94029808e323c5298c7b08c63b9c3f98a750342302469580b314a21cdc4ea805714b6295c0148d87027e39bc6fa87b91dde203420c8d911b4a227443989b509da26444c989c7037233740aa8b1b19fa07046848ae117b207246ef81bf11be21ac75f89c90b92119451380eb0bb637f40bb86730bda0ba446688590e2201920e4c00b14ae3704037808e8383213c34b8b5c8373296c00584530f72011c4ea80df015a267c0dc8ebe8343011c52989d500ae296c0148d870952215c02cc7371daa183c4ea889d10e6398c4da899100b100a652d8a53008e015c005802900ba294c02b80c314a9067675681c080bb275439b889d10e63b3436c8d4d136a26444c985410f620a6402cc75f033900a652a8a5107f602b422982db069639ac014805900ba0682061c04713aa1cdc307884d14b6014c4b9859b0016295c21b805b113a23ac36c8d4d1d6226c44da8df7065e264c4e384bd18320e744a5837306d2010406187c3184504960928a5a83630a845b1419d848e308a02bc00b033e067427c84fd09ea072c1e081b10b22015c3ff832b091d06c602389d514a61cdc0d88a551dde1ee40e48a568397011c4ea8a530e6e296c0d88a551dde)) (q (ReplayFast.packedGroup 6 0x1a6c39b879d00ae17bc3f4827b1b3901260448063003e16740498005029e062c15d836706ca13cc03c8513123e01245288851012e1d2c4ea850b000a363c76a816505fe00e40f781ba8127025404940978a1611a400281831036130204ac18b000a0aec52b8d9706e1024e00f850b08d2062c27f89d9168e0224031800505760a9c0fe8a5700960dc45c183d10e6e1e743cc87e8811f019c6574089800a037c0734063800a12040fd815f0216050c0b289d500c600fc52b406383160aec2858c6f03761cdc3ce87b10f1e2944068806a803f007c52b405787a22224609861113aa1cdc11b4049975a312200fc59d00ce006c27884f70b820014024801f113a2c7c0738caf12a6379c2e0800b057614344a4845b19960944145824f04c101262e0889d09ee13ac278818b000a0aec2ce8de701ce0dc40a78b830306018c02481ef0ba2254c4ea87370a1a2524080845b05be03343c781650442112a00fc3d5064a222c261401b8316001415d801b003e142c02b84f105fe295c01f80bc80af022404781590e6e2754285862d000a007c00d8e710b0215ec234818b0576167444e8a5700ae00fc5c1830f1d2e02f43ce81e317ee08843f48ed511ea13cc3088a51023e222422680cc811f019c6574089800a0aec0c581ed14ad021e7678004810704f424589391d0a302203ec509061a3114047407b800a29442e0835113aa10dc5b482bb01be3a5c58f807b0d4e18442e8839f123d01ee3f8825880f30d9c1b28bad131e144c04589fc80e3332434980d5091633b46478a5318f629d469580ec804f009c0b5406f81a638f2036ca53058e295c01f8511034632ec0e181b280cb1e1c0b28c2f00c9019e44e806680d70b7c427893680cf01ac23e85bd00ce16740ff8bbe80d727bc514887280d309ec0cd406780ce155c51483bd0ab60eec00289ef13a60aec1538c7310e5019e02b800480cb230c72a878680bb15cc102405781be0542015cc8f005501460b7805080a729440698d2080a32f646fa807a808f294466580a305a6129a020c45300d60662014cc1900ed002e005804114ae011c1a380290b7e296c46f851b1d0206a2023c041001600a42df8a5b00a2017400580290b7e296c02389d5057e295c01f85c110ae183c254805300ae239c4728891083e020c6fb8ed5165e00da02bca57008e00a400585bf0b822754254805314b61ee431e8a111b3e1b8424380570c1e215c4ea87370d4e3b543ed875d0eb21f4a02bc0570e9a2a4a02ec8df001600a42df8a5b0f72295c5088d9f0c461b84025805d001600a42df8a5b1322121c02389d501be170439b806507be350c5c1879d00f21fa43cc83d10702088416f806680cb1cdc4ea81dd112218340eb89b480bb01741ef8a57165e294406f848d07ba0f4428980a91df1017652b800b00960afc6a1837080b326d4041876116261e3202bcb2f10ae00fc15f8ed5006f146c0a780370d362ac465a405394b61ee41768987074a239c20f805280a3014452a8a570082002c02582bf1dee0dc2029c1270e85014652a89d514ae010401f800b086e037c02b804114aa0144029405794a201646a0845300d202b44cf85ef062a3b0444e839316450146023860f0052295c00585bf14b6146c15f80df007e18f450885c111b201c4311812500a21b8448a890f1dca229c05f405193aa1cdc52a82010f8601bc44883dd136a020c0f8876105be02ac0e382ae8083002c01485bf14b6295c0238a5300ae010402887b900ba16745118a2710120cb41a38737142210dc2e0842111be188429e8c1b090e222c4ea84c31d7205b439b8a5705b22274696837b05d6273428e837507860c6c18c890480bb002c01485bf1d7d015e005804100a200a42df8a5b0b82237c311809680a32274529804100ae016452a80511a12002c01485bf14b61ee44ea81631322264c0e040519b223694529804100ae016452a880d008e302466e815515c22f646478c7b08c629d476587f31a5602cc67e800b005216fc52d8a5708322c6c3dc85c113aa05047378df50e6e284402888df113a3afc2328623139a289c03280c700ba294c39b800b00521704696851d0b7e296c02b8a5113aa05040e4405d9bbe2de45cf85c901d6176c6fe8177119a05b43f8825900d901660058a5108a6011c01485bf14b6275406f80590f72098c75f40598016037c528845305b636dc0568d410b36295c21b80691cd6297c2f7835318ce0c940ab4057808e00a400585c10b7e296c52989d500820164529805d00ad016652a885709520162037c7c10f8612343a14069815a0b6c2cd815b02e10176023860f0052002c2e085bf14b6275439b8a110f72215c254810f0d4e1e2c37087dd11ce22444da875b0eae1f4c31d896d0e7d015e529804100a7166c0238029001617042df8a5b13aa1cdc52b805d0842106c36c8873113a0fe4197899105aa01f473a89dd015e015a020c00b14ae10dc01485bf01be01a452a8041068e166c6e0805314a2350452780e905b602b45d88e6b12f60f441c2820901ea0dca029c00b005216fc52d88d90c4601ba020ca530052002c2df806914aa1cdc2e080df0112011c5298029001616fc0348a5b13aa1cdc307884d00a6170452a804106260c7402886d9113a3ac448a890b122e021a044ca511a82114c056899f015a114c2cd89d50842) (ReplayFast.packedGroup 6 0x14dc52d893d13ea264c4c88bcc806314dc52d88df00ce00140c58f0103f607f44c7853714b625bc52a801f0b82037c6278bf905be0aec60281330dc227d42ac85891dea264c4c88bb90a16053c1668e5d098e132427f849d00f2073c3d78bb3085a11247078103123e00cc01880391ce1019e72e807514a2214c34889d5013a01d4528806710a61a440d28ca904e6025204ec89d01272944307896d1a9a22f419e82dc80eb2e4c2e08453012601d400280d3085210dc52b40758a6e01d43df8ebf003e345452a4075800a027429b8d15029e142c52a87c9003e30b437084870b120a0c0818075135a295400f87c9109e063c68f89910d2e20b46718aba80eb01d473c409d91be14dc52d409985be214c1c1409792a623f204ac85313aa1d2c144409386a2295a033cb93000a024c0338a5501b206f2033c8df0a6e019c2e08beb1de9024e29b80051bfe0d9c0498a510d22037430883dd003e1f244288d4b0c9a12344c0409394762952047c08b0c0101a6529814f0572295c12a806900962eb202ec05d14a61ad4024408d94b607fc58a825a8113295c21b83d118be00d409d408794b608040f98981003e2952036c01f00d9021615d8c9080db1b5c370406594b6007c4fa8067146d00f60c68733054d006e34a8691054d0026002808517de138c042801b14ae294c0c580650be2144401f85bd03fe034405282e51a7e295415a82ad057614dc23e84ff09a6148c01e8009189e237c6e8403d8406341c71e806c80370224528801b03fe00f404280870b7a023416f88530afe138c529408d913e086c0ef8a510c1e25b417c8c0c811300140428a51010e022404684e314a502360ff85bd0a6e062c44e81ac8113294400d860f010a001415d81ff0b7a08ac11d808909c6021a044ca5303162274044808d186500f60028a51010a07fc04385bd0d2a1a4431784e314a5006e043853714a2006c0f0821b11be187200dc0850b7a14dc528896d000a07fc01e8a55010e006c3e687c90f963aac49f8c58803716f40ff803d14aa006c46f8a0d182d0236528896d1d4a0be434a82a681130b7c4298d28807b0aec01e8a94810f2fbc042407994a225b444e8a51183201e2042c0850a6e2274696897d0e9a258449d4085800a14744e28c5d0af21d3c660407b801639e46a1407993aa19f2034ca5700160aec5298b2f06e239e40c4804b07a1019e52d801f185900be676802e805300a4528406594a614440d1406381823b1202fcbad15160f4202dc0d1011901660828c8f14ea04a202bca53022a39e4024c2bb14a6350c1b8403981a238f201bc487130e132c6d789d500be1474749401f803e006c281401f803e001452b8ac314a200dc35d80b6803f006c5148049003e21ca01bc0df03fa022c1db8a7a803f00dc4f6848714ae00e46e0800501be275400d8b1f0e6e011c02b83df03be350c5c1879d0fd21e6400f838102160b7c5f840578e6e264c4ea8891091a01641428734806f261c4f68487000a053c52b851b007e00e46e080df13aa0aec58f8371022a2cbc116874f1a86007c289808b0c1a29ec3f48a5110ae00da024ca53009227b44c989911d32123439b89d50036288c58f889d12a602d45e68259139a2ebc3f8816c8093006c5148872808f32246ca40398036140a00fc00b175a339200dc009113a172a004ca51003611a40048005059a006a004c0570b3a28a40028a51003603442e0889d0012294c15d801f00720b644ea8737009214ac29184e709e613d474b8bf500b6294422980d107ea028c6658d71008e0f5c1698611065e12dc63088c304420fbc52b88c90a2610dc633405b80b600c452b85c1000a37046cb891e80b7002452984e307aa222c6d78a5680930024529859d1452006c00f80390e6e275416c800514a2034444e845300c6001400d85c114a2012402d8a5680c7018c1fa8ccb1ae20b7c169861117ea1fa4353806507ae1e740b288c90cce140421684671765018e2ce83d5064a132c261405785ca06d2024ca51000a046c0048a530b3a006c39b89d508a617040688b6f07661ab4289891f175a0f3c12183450c22044c1f183db09862e5c2168e7314ad00e65288453000a034415d852d05c202140438e07165204040fd84ad1559007e0ac800914a6138c52b8005029a133458f8a510036237c0048a53093e05a4127899100f63a64246401b8b3a227400f8de70036001452880d105c2254c09b401f800a294415d801b032e101c4fd401b8012294c39b89d511be224c44e8005144e288c1288123016a1a8c352869f137a1c4410c88590f1e1f6c41d400993aa012400f801b0002237c004861d14ae015c254400980920014047801b11be053c28584691452007c044889d03160aec0338b1f0b3a0024002814f05762d1c04b810900d1002674b800914a20cac285846903160464051827b02220f9c1f482d3020604241ff8405095e1902004c009061e295a004cb3b14e2002401c8bd509e6041c0dd816503de147a004c50b08d213fc0044057869e032200dc049000a11a40448063003e006c2ce80571036024c5288d5105c217bc0fe838e80af01240c380570092007c03c8a568127062c52b842309a630aa03cc18b06ae101c6e240578092023c2858469000a2274031801b0316015c4b68e8480af237c52b8a51029e0aec01f83711706))) (q (q (ReplayFast.packedGroup 6 0x7c061802c8013295c00e80d514aa0174026801f1d3219fc04f800514ae1424005805d14923a6401c8aa91cde034400e80d50cf2302433f8d91011e369401b8d091992323c09c8083163205cc62b8cdd171e036c15d805b126e0b9416985b100322c9c70f823b01a62e5c6fa843b11e20e5403e80e116f609fc6ef8b37001200ac0d58ea900a2009c6c98024813f0204033405b803a016a047c08f003a030a047c01d14ae01740268a55003e227439b876b017202644e08073013e34c202dc0c3010d00760028a5706a210dc2e0801d00b62da45d6405b800a00dc08e8f0080b3016c002400994a631ec01b8d090016332452a80590012302474c80c107a5016e186805a80bb001415d8128808700dc6ee4025966a0332011c005175a023c1e84019800a002c15d83970736008c4d480190f3617bc122401d800a067c1ee80d1009a0aec52a801f004a010c20b8a57019e17443728611003a0f541fa80d50cfe019c39b889d13aa0324100808100d6220412f4043813a295201cc043009a295405e823900d9009652a800d0022005c026801f004a010c0464025800a0174012819f0d5a295c21b801d00720f5202ec0050ba2295a00bc0050402017408c4013800a004c00b81fb0231039630487e680431604161401d8042007418a80fa806f000c01b40bf800602fa071c00301c9015e001805681bb000c08a406d800601b2033c00300cd01fe001807e803f000c00f40478006011a041c0030106296a06cc003022e296a06ac0030246296a069c003021d033600180e28193000c10b8a5a818f000c2818a5a818b000c08440c38006041a04dc0030135030600180fc817b000c6d340b980061b8a053c00305d9028600185e714b502760018cae8133000c6cf4097800603b2046c0030dc1020600180e880f7000c733407980060372039c003019901c600180c880c3000c063405d8006198202ac0030185013600180c08087000c6d0402d800627d200dcee70916118c603813518f5000e07785370005002608f8a52800f2d94021400394ae001415d8003018a16442b9800508d607fc00d80eb11c60ef462580490012029402a8a5101a2001c05c804d00e6046c52a84e90ef61e74147812d0486059428f400780aa30240028003018a02842b9846b0b2203ac1de80090092238c0798ddf12a633242a38c6517822a0c29a8e6f000e2f8c6c88df500f201c461480db1d0600b202ac57303fe0432004cb1500a9000e52b80610012001c63d80a1199201840ff800508d6039c06a82c501ea238c2b980f31bbe295c0048be31cde34246c8889d1b4a151c4a98bc10ede1ae46fa8a5118120414676802f02e6023403c8e8301e2000c0884007800a11ac00d80e703fe028407a83bd0776238c2da857301e6017407c82bb113a00fc3c1814f16b2146c16780811a9e01ec18d849f037618fc16f80f7098e13240f48d07012e029c39b8d2d12a634c41e589e31ce62734481896b000d02360ff808d032a0212004c1ff00120034009810a80c307fc4e980f4804f36945ec8df5004d015e451807f0456077c09340419b82015a01bc89d006e040c528403780c22f2c0028a57018222740698453006e0014060801f0cc21b842c480ff00d100de52a859b013a2d8c0728037008229540f980d9013202f206cc39f14b5027604e8a5680c3030444e8ee8804f124401380608083294c52a8b49000a0364529814f024a010202cc899043608ec02c8121181104a6529818b06e1016e15d805a80a7014c00240d781ae005477c408783fe021a05bc00b016d02c60588004814f029c528409b803e026a02fc00b00bd049e00f8a14816b10ac05a4039857600e203fc01f00fd039e06f80e68103002c0404125857608b200dc01b06b903560058cc901aa04e45758c8e823f31ec02c411998e63c02005c00b000904560c08a5a806f00dc52d408d80360232036c06d14b501fe03f8a5a803f007c52d4047808e296a078c01b01e100b600d802c8223006c0e2410f836e296a086c01b02e9042e00d825a8213151452d410784a2296a081c5cb14b503fe6cb8a5a81fb1b5452d40f580363c1a079c01b18fd03be00d8bee81db374c52d40eb80361582074c6d714b503964c88a5a81bb279c52d40cd9406296a064ca0914b5031e3e58a5a81871f3452d40c191be296a05fc99314b502f652a886d0e1902de1ef864d03a6017a05ac449080239ca059cd0b01f9006e00d85370a0502c608c811b0c4d02ae00282bb014902a65b080a5800a1d3c39b837080bb017452940a394aa1c5c20440a18016001200dc89d00350256528860f10ae3c2435387191d55006e52b801b14a20014086809501e5006e0ff847d0b7a16445df896d0a6e001415d81ff0b7a0eec1de8c73003603fa04ac537080d01960328a3b14a9019629b819700ca0d4452b40658b82037c5c98a570a12237c7718064806700cc100809514aa02843e48a5b0b7616ba050c0a10cf22942050c03304023c040b48a56812b1a5404a86910066080415d893705be2f740188a530b8200f417a868f01b2028400083d3060e2d5204aca510d0a30e2019c033012a2952019c0330b3a007c52d85bb076a11cc19d40a18b820aec097409d8b8205a432740958d0a19e40be407980ea1a14684407594a631ec02c86791811019e6c58a5a8067) (ReplayFast.packedGroup 5 0x140008a5500c2001c00683b701ae02bc15d8a57014a006c0144001800a003c004800714a2295442b8037006200cc032801314a6144c7848077034a02bc06b83d100022e444ea800714a2183c4b68a55012a1cfa007c005001e037c095843714ad003e01b80050b82002448f80cb14ad002600283670012295c21b85d106fa319a004ca55001a004400b8005000e294452a8857003e00c4019806514a6183c4ea80950146024a003ca55002a0154004804d000e0274007806114ae00642c480d9013100664c6848708d202ac3a14015800e295404e84cd029a013400f808d005a1624243849f14ad003e52a809d029a013400f809700ae295c0468487099a162424f4009800e0024002800b14a6052415d8a5700962cbc12a803f0a360f445d681af0116018a004c737000e013452a80a714ae3a64004848701c601b42c4898c801327540268a55003e00b404c831700c201542c4874308d23942003c007002a1cdc00d80c7002a3a640028a55009a029c52b8dc1001210dc00f808100da2be40338589090e0f7c00c801d0a3a189c01d80c1001e013c212836e803b005400387371a59006e11d823901c61d0a00cc005086e0aec048806f006a017a007c00501a2114c6b88a55003e2be42438dc10162189c080877b022600ec14780af0ff205941108a6680130024003801513aa227458b8e9900f500260028007002a295c21b8a55009a029c15d801f07be077c02a806d005a1624243889d1b821c4c28e80b1001e00142c4848714ae02c400c8dc107be034415d8a5511f2006c004805f028e024424f8c77016a011c5d98dca801f007400780350036022431f80b2803b001452a804d014e007c02a802d090e295c6e083df0576002402f85270c7e254c59c401b800a114c1ef8a57086e0aec52a800f006a022403783d5018202840224015802a001c0634015800a29540268a53029e034415d8a57009601a428d803f086e01242c4806f0116026406e88c68013001406884530a26008c00a883e800f001401b8007032e010c04280c3010d001e52a809d000a295c52a805d01a20aec02d806b001200f45fa8c691b22023c6d280371a12002c6648c8f0272006c58c817318ae04d400e80d500ea2f645b2802f05b201646ef8177028a001c70f8d930bba21ac7378e831d5a03346b18dfd018a37d200cc005088a0082004c4fb000a295452b84690a12002418a8a4902ce02745544009800a295452b805d01a20aec02d806b08d2007406a800906360c6400c8005009a295402a80611d56207c4a986a1179a34c447e896b00e601c403c871110ea22cc45887370f15006652a801d009a)) (q (ReplayFast.packedGroup 3 0x116c01b80df03e60aec00482ab084225b44b38a510b360e0c056805302b602ea004c001000e0b6c4b68a50800f001c0028003113a0aec52b867f0d0601ec0544007809a22744a9894a8007001400080371872294444e8003020500064a9800714a20134000850d14aa030403f400194ae00140048a550002001c52883dd0135002652a801f009a0004046858900163704020800514aa007c0268001005a02fc0038a5101c630640468589057602dc0728066800300046e08a5680030004004800d000a2954030805511220aec0548a56801b29540308055000e2944071807b07ba0f4458a8857083e2d543f280288013) (ReplayFast.packedGroup 0 0x8003018d00060028001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840082090000000800020000000000000a0008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840082090000000800020000000000000a0008000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840082090000000800020000000000000a0008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 101, 103, 157, 175, 204, 207, 213, 219, 230, 235, 250] 0x4000840082090000000800020000000000000a0008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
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
    exact (j8.mp hpred)
