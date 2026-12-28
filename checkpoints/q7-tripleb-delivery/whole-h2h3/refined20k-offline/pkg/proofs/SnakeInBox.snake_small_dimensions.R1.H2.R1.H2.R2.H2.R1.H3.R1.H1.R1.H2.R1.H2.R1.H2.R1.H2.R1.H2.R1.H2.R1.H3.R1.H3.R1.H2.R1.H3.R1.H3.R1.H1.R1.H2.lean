import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1dc39867) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de39c5786f)) (.fork (leaf 0x13e2744d88b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ee39c71867)) (.fork (leaf 0x15e27c4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc357f23c)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x79072)) (.fork (leaf 0x1822844e821) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x12e82c)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023846f8a1)) (.fork (leaf 0x19226444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb255d2b8)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x14227c4b81f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe9dcc252)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d239454869)) (.fork (leaf 0x16a2744a893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd1d9c336)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1318b2)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x114621440))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ba2744d88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe45c124e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a224446889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xca58d240)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xff5f73ec)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ca38c52865)) (.fork (leaf 0x15a2744888d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba56d236)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x149862))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf15db256)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141852))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xd95ab248)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xde19c27847)) (.fork (leaf 0x1d22a452889) (leaf 0x154878))) (.fork (.fork (leaf 0xe618c29833) (leaf 0x10a60d264)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23646a899)) (.fork (leaf 0x1021e43a869) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xca15426845) (leaf 0x17a2ec4e89b)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x145683504))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12789e)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce31c53867)) (.fork (leaf 0x11218f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc6d8623e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x12620c09803)) (.fork (leaf 0x16629c51883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfcdf225c)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d6394718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb6565234)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13e26c4781f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xeddd4254)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd5da4246)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1622b41882d)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x152874))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x10760740c)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 24 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa3746689d)) (.fork (leaf 0x18622c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ba36c6a8d3)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1141f5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe6dc638a)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a625449883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xce595242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x7e0dc0f817)) (.fork (leaf 0x10e1a5) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x1025fd3f8)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d239c718c7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x126645274))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbf57723a)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x5702e)) (.fork (leaf 0x1c22844f899) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xf55e3258)) (leaf 0x10f1cb)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1722644b889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdc5b1360)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xea1cc32863)) (.fork (leaf 0x1da2b44682d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ce12422)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 19 6 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ee1dc39837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc4782f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023c4748b1)) (.fork (leaf 0x1762744d88b) (leaf 0x143856))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe05b924c)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de39c638a7)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x640a813024043084)) (.fork (leaf 0x1101a1) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xfb5ef3dc)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce394718c3)) (.fork (leaf 0x19623445883) (leaf 0x138840))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xb4561234)) (leaf 0x360300588ae1582a048030))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17e2844f81f) (leaf 0x14785e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a824)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1aa2744c895) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x123896)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x106605262)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 1 2 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3546689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x115623444))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3946a8c5)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3545a875)) (.fork (leaf 0x17a2744a81d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe5dc4250)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x121812)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2b452825) (leaf 0x14e86c))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x130830)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da39452865)) (.fork (leaf 0x15a2744680d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xbd5732e4)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7)) (.fork (leaf 0x1822844f89d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12c8a8)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3ac728ad)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdb5af24a)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x15587a))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x133836)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x17e2dc578a7)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x10f19b) (leaf 0x146685508))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe35bf24e)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16224447889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc8589310)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d639c71863)) (.fork (leaf 0x15a2744688b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb8569236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x12b826)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16e27c4c897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x124898)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x20230440841)) (.fork (leaf 0x1722a453889) (leaf 0x153876))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13224444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63cc758e3)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe7dc838e)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x122894)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x1035ff3fc)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x11218d) (leaf 0x128649276))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xc157b2f4)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x6604c)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf7de825a)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b22644a889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdd5b3364)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023f44087d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x10de14426)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 15 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23646b899)) (.fork (leaf 0xee1cc33837) (leaf 0x110619268))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2c45788f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xdfdb824c)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce38c63867)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc3d802fe)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x610a212422843084)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xfadee25c)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x11e23445883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb355f2bc)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x112a23)) (.fork (leaf 0x1be2844f88f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeadce252)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd2d9e33a)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x105e04262)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c23746689d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63cc5d8b3)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744a88d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x128820)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1a228448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xffdf83ee)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2b44888d) (leaf 0x13a844))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xbc5712e0)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5)) (.fork (leaf 0x14227c4e899) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf25dd256)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13d673282))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12581a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xba16c2684b)) (.fork (leaf 0x1d22c454889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ae0e264)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13583a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da394568a5)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe2dbe24e)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x12223c46889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc758730c)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x18620c21803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x12f82e)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d639c718c3)) (.fork (leaf 0x15a2444688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x11b806)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148860))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xee5d53a8)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1de3ac6586b)) (.fork (leaf 0x10e195) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd65a5348)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xee1cc1b833)) (.fork (leaf 0x15229c52889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xee1d439853) (leaf 0x1328b4)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x18624c41803) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac738e3)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xe75c738c)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d239c64869)) (.fork (leaf 0x16625c49883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xcf597242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x4207c0e81b)) (.fork (leaf 0x1131a5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x102dfe3fa)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x10e18d) (leaf 0x13b846))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xc05792f0)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x5b036)) (.fork (leaf 0x1822844e899) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12d8aa)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1422644a889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdcdb2362)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x10d613424)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15e29c4782f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762744d81b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe0dba24c)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de39c53867)) (.fork (leaf 0x10d18f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11f88e)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16629451883) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xfbdf03de)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19623c45883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb5563234)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e26c4b88f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xecdd2254)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1408d0))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xd4da2246)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x106e0640a)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(prev h 24 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x12622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da3ac668cb)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x17a2744681d) (leaf 0x1458da))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe65c5388)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e23a473869)) (.fork (leaf 0x13625449883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcd593242)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xba1540e815)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x101dfc260)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca31452865)) (.fork (leaf 0x19a2b44680d) (leaf 0x125643484))) (.fork (.fork (leaf 0xde14427847) (leaf 0x11d80a)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x4e01c)) (.fork (leaf 0x14227c4e821) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf45e1258)) (leaf 0x394368670cc1963084504a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13225c4a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdbdb035e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1da2b45288d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10c611266)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 19 4 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1f61ec3985b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee39c5b8a7)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422744d88d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe3dc024e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x120890)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x19222424809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xfedf63ea)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e639c718a3)) (.fork (leaf 0x13a2344580d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb956b236)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x10ea1b)) (.fork (leaf 0x17e27c4781f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xf05d9256)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd85a9248)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xda19426845)) (.fork (leaf 0x1622a452889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x109e0c264)) (leaf 0x1be35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x10d1df)) (.fork (leaf 0x19224444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb155b2b4)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4d897) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1298a2)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd159b244)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x150870))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x103e003fe)) (leaf 0x3a43c86d0d41a630849052))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239c53867)) (.fork (leaf 0x13e2444788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x11e88c)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x6a054)) (.fork (leaf 0x1c22844e891) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf8dea25a)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b22e44c889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12689c)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x17a2b44e88d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x10e615428)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 16 1 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 23 7 (by decide))⟩,(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc5382f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x114a27)) (.fork (leaf 0x17627c4e89b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xdf5b736c)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ce38c638a7)) (.fork (leaf 0x15e27c4788b) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc357f2fc)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844e821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12e8ac)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x202384688a1)) (.fork (leaf 0x1922a444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb2d5e2ba)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17e2844f88f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xea5cd252)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1aa2744a893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd259d338)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xda19416825)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x105603262)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021fc3b86f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x107147) (leaf 0x17e2ec5b8b3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13a26c4681d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe45c1380)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d239c728c9)) (.fork (leaf 0x16228448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xcad8e240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xffdf825e)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d239462865)) (.fork (leaf 0x19a2744888d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbbd702de)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023e470881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf1ddc256)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd9dac248)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xa213c2684b)) (.fork (leaf 0x1722c454889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x10a60d418)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x17a2d4568a5)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f63cc69873)) (.fork (leaf 0x17627c4d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe25bd24e)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11318f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc758723e)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x14620c11803)) (.fork (leaf 0x1c62cc51883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xfcdf23e2)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13a2444688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb6d66234)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63cc758db)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xee5d5254)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd5da4346)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1622bc1882f)) (.fork (leaf 0x1101a7) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x132834)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14624c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3ac728e3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14c691520))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xe75c7250)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23a473869)) (.fork (leaf 0x13625c49883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xced96242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1111a5) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x102dfe260)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d239c718a7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xbfd782ee)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x5a034)) (.fork (leaf 0x14227c4c821) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf5de4258)) (leaf 0x1181cb)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x142854))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdcdb224a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x10d613266)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 19 7 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1dc33837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2bc5382f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe05b9370)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de39c63867)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14e29451883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xfbdf025c)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce394718a3)) (.fork (leaf 0x13623c45883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb4d62234)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1be2844f81f) (leaf 0x1478de))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12a8a4)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63b47586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x140850))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xd45a1246)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2bc53827) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x106e06262)) (leaf 0x1ea3746a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 13 6 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3546685d)) (.fork (leaf 0x2022043c841) (leaf 0x13683c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1ba2744a81d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe65c5250)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x12e25449883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x121892)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xde13c1780f)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1308b0)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2744680d) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xbdd742e6)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x87)) (.fork (leaf 0x1c22844f89d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf3de0258)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x10d197) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdbdb024a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xba16c2a853)) (.fork (leaf 0x1622b44682d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1338b6)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61cc3585b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de39c578a7)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1422744d895) (leaf 0x144858))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe35bf37c)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a224447889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x120810)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x15222414809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xfedf625e)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2744688b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb8d6a236)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x12b8a6)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd7da8248)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xba15426845)) (.fork (leaf 0x1d22a453889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x10960b414)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x15224444809) (leaf 0x13783e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb0d5a2b2)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14d693524))) (.fork (.fork (leaf 0xda19422825) (leaf 0x129822)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13a2644a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd0d9a244)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x103e00260)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c638a7)) (.fork (leaf 0x11718d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11e80c)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x6704e)) (.fork (leaf 0x1822844e891) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xf85e925a)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1722844c889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12681c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x10e615266)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 16 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23646b859)) (.fork (leaf 0x1ee1dc39867) (leaf 0x110619430))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2c45782f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023c4768e9)) (.fork (leaf 0x1762744d893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdfdb836e)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee3bc73867)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc4581300)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2402803004003004)) (.fork (leaf 0x10e1a1) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xfb5ef25c)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d639c728e3)) (.fork (leaf 0x13623445883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11a804)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4781f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xeb5cf252)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3ac7186b)) (.fork (leaf 0x16a2744c895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x123816)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x105e04406)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 13 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3783f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ba354668c5)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1288a0)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d239c72869)) (.fork (leaf 0x1a22c448889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcbd9031e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1005f93f0)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da39462865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xbcd722e2)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x85)) (.fork (leaf 0x14227c4e891) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12c828)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12589a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d22e454889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ae0e41a)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3945a8a5)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e634c59873)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x146685286))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe2dbe37a)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc7d8830e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x12222408809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x12f8ae)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d639c718a3)) (.fork (leaf 0x19a2444688b) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb7d68236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x13e25c4781f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xeedd63aa)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ae2644b893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x124818)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a453889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xe7dc8250)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d239c54869)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x122814)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xba16c0e81b)) (.fork (leaf 0x1171a5) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x1035ff260)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x10f18d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xc0d7a2f2)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x5d03a)) (.fork (leaf 0x1c22844e899) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf75e725a)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e23bc758af)) (.fork (leaf 0x1722644a889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdd5b324a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15787e))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x10de14266)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 15 7 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235464859)) (.fork (leaf 0x1021e43b869) (leaf 0x11161b434))) (.fork (.fork (leaf 0xca15424845) (leaf 0x14227c4e89b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3d479873)) (.fork (leaf 0x17627c4d893) (leaf 0x145683286))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe0dba372)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ee39c53867)) (.fork (leaf 0x11018f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x11620c05803)) (.fork (leaf 0x1c629451883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xfc5f13e0)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d6394718c3)) (.fork (leaf 0x19626c45883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb5d64234)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1be27c4d88f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xed5d3254)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16a2744a815) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xd55a3246)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x108a0f) (leaf 0x107607262)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 13 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x14622c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1b235c6a8d3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x10e1f5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xe6dc6250)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16625449883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x13a2540e815)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1025fd260)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x11d88a)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x5602c)) (.fork (leaf 0x1822844f899) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xf4de2258)) (leaf 0x10d1cb)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1422644b889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdc5b124a)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x20238440861)) (.fork (leaf 0x15a2944682d) (leaf 0x15687c))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ce12266)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 19 5 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021f43685d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x148689288))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe3dc037e)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16224446889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc9d8c240)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xff5f725e)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2b44688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb9d6c236)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x110a1f)) (.fork (leaf 0x1be27c4781f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xf0dda256)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16e27c4b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd8daa248)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xea1942a845)) (.fork (leaf 0x1722a452889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x109e0c416)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1141df)) (.fork (leaf 0x15226444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb1d5c2b6)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14227c4b88f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xe95cb252)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2644a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd1d9c244)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x131832)) (leaf 0x1111d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee39c718a7)) (.fork (leaf 0x15e2444788b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc2d7e23c)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x73066)) (.fork (leaf 0x14227448821) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf95eb25a)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdedb624c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x134838)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 24 0 (by decide))⟩,(bitC h 40 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5f44b8444d90b62174129444b8642112620283e4881310244a1897488871fd4221444785520aac128444588721f4c221c7f904ad02060408684888325c430e8a1b0c2d101e20284070d5110fe07380e904a910f6494891b07d910ee3d687b104a510e64be87cf04621f4a21bc2a7054a094221acdff1c1d0cae1958c6288670cac63044318656317a217c32b18b910b61958c5a85170a2c5b9442b85162dc2213c28b16dd10961458b6c88470a2c5b54137826e2d9220fc13716c5104609b8b60881f04dc5af43f1826e2d7209cc139168d0f5609c8b4487a704e45a143d182722d021ddc139167d0ec60058b36875f0bac57043a985d62b7a1d2c2eb15b90e761758ada87070a5455f42cd859a2aba1c0c2cd15590b3e1678aa085db0b3c54f429195220bb41488a8286a70bb453f434192ce1cda19ec9670b590cee4b385aa867325ac244433792d61212110c969044104764b2811c811f25a4047432f8c4216842fd432d98ea1d1c63b432b98ae000462c4323969216a45a5430b8d621acc35a86b704ae0bde3d087a513190bd640a82f305ad0b860bc8970859723ec4b8805b12f50b264b785fb13fa17e2149cab715720a3e267897282732cec12e8b3c826f2d645ad8135826a172c2e68975027225fa09ac971026a04dc4ba85cf12fd0a365a489c516950a2e5b3826116d109c6286897681a72c9c5928afb137d03460688b108017002c5908b110212002c17282eb1642034c5688ae115e6002c17582951642034c5918b0916162bec5778adf05ea2b3a084cae5137a2b9a069cb11158e26cc564400b85ee034c1758ae305ca2b541708ac5059a2ad4084828b051a0a3c1498271001638347058a448017002c529427184e22982149c2c914d50a3e1498a78851b0a3c544428b85162a62084c2cb154d034e17582e5052a0b341678af715f22b945738ae115a22b4c5638ac1155e2a840698291051a2a045418a7d14e2042453740d39522034c54542f785d60b9414a8b0d161e2bec1778af315c22b4c17acabf156e26bc55c42ef95f62b944dc8ae685db0bb4536825914dd0bb61468a7085d72b5c12f8ad885cb0a541708ac2852b0b94175829505220a345498a95151a2a045418a7d14e2041c53742eb859e2a8a172c2cd15610b8617082cf05962a92170c2cd15650b3e54d800315390b36554825b15550b2e1458295152d0a2e147828b150d0a3e149828f14ed0a4e164829314d10b2616482cb1c16382452142cb80162942164c27114bd0a56145829115090a2e147828b14e90a3e149828f14cd0a4e14982951c12381c52042958016293a149c27114b90a46145828d14e50a2e147828b14c90a3e14782911c0e381451f429180162932147c27114b50a361458a63051a0a3c7018e0114750a3e0058a48851b09c452b428b85160a347028e0314790a360058a4a85172964138c96914a9002e4b28a46801300244fd800a84db00244fc800a84d700244fb800a84d300244fa800a84c700244f7800a800f00244ec800a800b00144ce800684c300144cd800684bf00144cc8006800700144cb8006800300044ca800284bb00044c9800284b700044c8800284b300044c7800284af25ac4b3898884ab25a44b2898684a7259c4b5898484a325944b48982849f252c005424d9292002a11fc947001508f6485800a8477210c00542398eb6001a11bc759000d08d63ab800684671d5400342318ea6001a117c751000d08b63a7800684571d2c00342298e92001a113c71f0005089638e8002843b1c6c00142178e32000a109c71500150846389800a841b1c4400542098e1e002a102c5e7000d08062f2800683ff178c00341fd8bc2001a0f4c5df000d07762ee800683af176c00341d58bb2001a0e9c5d7000d073e2ea8006839b164c00141cb8b1e000a0e4c58d0005071e27e8006838b13ec00341bf89f2001a0dbc4f7000d06ce27a8006835f13cc00341ab89e2001a0bbc4ef000d05ce276800682db12c40014161895e000a0afc4ab0005056e253800682b3129400341438946001a0a0c4a1000d04fe24f8006827b1274003413b8936001a092c499000d044e24b8006821f1254003410d889a000a085c44b000504262238002820f11140014105800e110c0024103800e11040024101800e10fc00240ff800e10f400240f7800e10ec00240f5800e10e400240d7800610dc00040d5800610d400040cd800610cc00040cb800610c400040c9800610bc00040c7800610b400040c5801210ac00540bf883e002205ac411001102ce2078008815b0f4c004409f87a2002204ec30b0011026e1188004813308bc0024097845a001204ac22b0009024e1138004810708940024079827e001203bc13b000901d6087800080e7042c000407182120002037c105000101ae081800080d304040004067812e0012032c0930009018e03c800080c301d4000405f80e60002024c0710001011e0378000808701ac002404180d2001201ec067000900ee0328004806b018c002402d80c20012015c02d000100a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1a122c9c9750b921be43554591958e0234564458f964a2c9c2c6c57f0af2095a2c5c25f04a9162623085fc8ae716fc30c4571904e20844c6456f87f2243c1f745638d1625ca1c2cd8d070a363a2a9c8e711b9153e4bf831106ee0d922a6c46f04a514164b886170a0a056c12b453d8f9a25f2295c68312e514164b8808f03a6185a27ac9710e0a170c04743eb87d62602278c84f10a2094a25dc5f712dd12ce02b827e894f159c12b449f86e60dd412a449992f60a144d4828885071e7c3d48256846325f43e98a290fa907d63e7897c835f1fbc0d787e483c715ec2be898c839b2294450889f1146095c2ba81cb8aee26320e4cd8d114e363a0bcc80f1026095a0b9c4430fa905b6318898c82c323c44bc415f82321262047c61512e1017602e897a80ef2ffc0f18c00807b16042c1898c8077130c29840378c8618fc4c640358c82191c4c6403392e225ec28c83c1099e09fc0bc809300ee0952011c02312b625da018cdd11ba612cc48e897c8053186c5018618804f20244018256804b22a4457898c804700cc4b78979006200d401e8037000600a4011802504b2023c29e80e103ea23bc2938027092a07744bc849f12de260429384a709e223bc24d8257039600ec4bc849f0e461d843c8403b84a6130c4be851d106e05b2013c029004614f401e849512e200940148027006200dc4bc803312de008c01a808f0a7a03840fa8981094e23bc24f803d0076000c12c897f12f60a1c14183cd0e8e057c4b785270391057e0af84ef12ed057e4ba897f12f2127c0af8a1d0b8e05844bc849f046225fc2958855113a13d412b81730fd1058612984bb0986095c4be851d0ec61e4c117879082bf25d40af86fb12ed057e4bc849f046225d44bf81cd02c2057c49f86a2839b25e424f897512fe139449f87e90d46224c29581cc89e31594264853312fa141428e44e790ae215412941cd839a094a26fc7610f211276141897a83eb1274011853d005225e4019803712de00f40fa897b050e1254141897f12021d1c27885bf09ce23bc26f44f192f200cc4b788ef005214f401e8023092a25fc0188037004a00d404780e112f2127c019896f03ea128c00184f089db2ebc5e2449d806625bc4bc88ef12e214f40478033006a00f401d8037004e00a401180250a9a12744ba897b050e125414183cd12fe1d1c27644af8a3a25f224ec97101c225bc0fa849d095e137c4bf897b050e0a0c1e6874709cd15360128023006a023c29e80e1005200c4019896f007a00dc001854d0dca25da2a6c979093e128c278849512fd152e396825689e308c449b85170a96282c0b984f10fdd152e49b87e90e8e0a1a2a4c7ef14161fa228ac6d712ed13c6278825689e7166c4b9416d92f225bc4c08497094e149c4bb897912de23bc118897f02da126c279856504ae14544bc87230ec21e422a0c7d712f914560e5825282db13840b6844e839725fc2e281cb11f6145227cc31109f114f6180897a8a5725e410b82250f2113ee3a2825289d307140db852e87170e2c4c5417d92e2060c4e4817c89571e6c25542399b7a09a46df41f58dca25da0d7c1af047107264bb897112de25e428184f3036613a44e381f502fe0f1c1e083cd12fe122c36b81610392094c42a84fa89d325c40c1817d026a04cc1e6897f09de095c28a885510ae13a412944d39b1a363c45a88b704ad12ae2b58844893b25c4099818303ea25dc28184aa811f00cc4b7897911de25dc01284d30052023c019896f006e000c12c86e5093a25ca293c6e512ed149612b872d0fad14864d880dc893b25e424f84cd098e25f424e851d85aa27ac168451199de3412243cd5504c6355a048cddd0a21023e0128023005200c401b803512f200cc4b784d3090e00f400d80170022003404689b10122023a111c6ad12e9088618b83e68123088404883cf044514664bd83c10505145e3db87bb05a1145627884f509ed12c62588de68a2312c46f244fd9142227c4c644fb8ec2237227cc3f707dd13de44c897e89eb25e411982370f1d1276260849c89e71b94281853289e325e4114822b0f1d13be4b786e503b913b64bf88531272170444944eb8d661ab2274c4c112e507764b785f703ba17d226fc4df12dd139e4bf8895146e2262118c1bf0462095a257c4af12dd137e10081fd0be5129e24b84a712ed08c64bc8231046a1e3a26ac6550b29134e180897a89a324d44c644ad927e12b2118c1bf0461133e4b883c102f912de3118627131912d66c683771b1d12ce6e883fb1ba512c66f0826b1bc512be0e781d30be512b62e486a28957289436b44a78dca140c2984497903e125a243c9770dca121a0c1c18312e112960e281e904ad128e2988a0f0a5d08861438495044212863a3897e893f20cc40f82d4893b25bc4bc849b0b36168412982570ebe1c8c3c8449b8bea25ba24cc34713be0d2224bc829106625f415082d2846308c412b42398472095a0edcbff03b63002222c44512f912564bd828713c20a0a143c28712f5123e180897a811b02342738974891725bc372847889130fa44c0448788f6037416a8503106614c2242c7270f2111ee40f850b0a6111e64b7846711de17d223bc343069601e41b9825488eb25bc23286250bf911ce4ba893b0d4511c6099836088df25c42e2861488bb09742cd8594889f1fb451587ea82fb) (ReplayFast.packedGroup 6 0x121e6d084328863351c218442f9a8a10ba182cd43090e0c146a74487890e356a2e9ccb90b5f0cb4651442798e6109a212cc710849104663784108b5b31ac207432d885a16b42d78c69065a31e22d7c5af190d16b62d68c94865730e419543d1986e0f421cecc35073916ce6188380885b1a4c21685b3185e174c61f45b38b663132349cc190d1b300c345cbed0bc72f5c2e5cbc30b572eb42c8cb9908470eec5c243f196560bb21ddc5890b22108c1f88b4d16520eea2c8cb7516ed1626589843595d22bfa149ca7d05250fe653d8292875f0fe41d785ab1be90ebe1d78dfc87f310d41fc85ab1be50fe61d78dfa847308e46dd83f91b6108e611c8dc4886710cc6dc83f91b5d10ce11c8dc2886310c41828d528863121c6af442f885e0c146a8442f890e3572213c427085e0cb4640442f8b5e323a213c5ad193910962128427065a31fa213c5af191910962d68c9a88231044212832d18f910962d78c8a882316b464c440f881e10441968c7a882316bc644440f8b5a325a195c32b081e174c623440f8b6631521e8c43307a2174c62243d18b66314a1cec431073a174c621439d8b6631421c0c42f0702174c62043818b66313a1a9c353084e029c5a8841086a72dd45bd42ed85da109420783d1169d0bb65ba8b7885270e742c8829307020bb41a985ca86130c244bd416d8fee1fcc0b68442891f1d8c3b3848f05a1044612e8151025a04422b9c2e90bc512e612d84bf09710c564b886210ae5078e12e8315022e0442050c96f0c4a162203dc25b0142022c03d415f86ea057a0e6c89f1142078c0e6444b80ae25ea01dc50700750cbe197896e885307ec383441988962602004c3bf00120bfc20c84288d1314cc503853887db25cc3468a090d15051613083750252061c08c814487d326041f689ed07d1148629080e08c2f185c4b8461d8c3a25c2343c3ed13010f961f2898087df0fbc4c0436186c225fa342c6ab12e91a0e35389748d031a244b9467b8d0e25ca337c68d12e519ae35489748cd31a944ba46198c3225c230dc61b12e117f62fe896e85730ae44be466580021c8232fc2691219197644a897e8c8f22744bf4643912e25fa135c26b12991906002875c8c7f224c4bf4421913625fa136c26d084113fe12f84fe8c731f544be46338fa225f2103c001040d18563e9897c8953000c254461384c62112307c79912f118363cb89788c13097408842bb857625f215ec2bd12f90afe15f897c861b098c186460784b601ea017c259005d05fe0bf897086c70d8c4bf436b86d625fa1b4c36912fd0d9e1b3897e82f705ec4b8416982d225ba0b1c16312dd01b6001806c82cb05944b7416782ce25ba2cac25d0b2907460e889748407001c1014281850225ea2fcc5f912dd17ee2fd896e8c0b1e3c4bc45f58bea25ba2f6c79112f111b63ca897885130a244bd427f84fe25ea1f3c91913010f4e3428972874b0f9c4c0437d84b612e21bcc6d712ed0b3e004842882130de41be898a808b01144bc846d12dd029e1e980a7165e034c5928b27166215b45888b1516020b3c572827115cd029e2f683a5162204242f680a7059e2c0c574839d0b220a4c1c082ed0b960d4c53d89a314f9042657d8b0102120b3a053cae5014e2b9a013cd1b004e3472121c24304960942301c0b1015e0942300c6e1099a14d22fbc2f310360b522f9c97102a204b417045f1975218a45d5431b863609422e5c5cb151d0e961d28b18806300c46eb45ef806237522f6c3a516350a4e1498aba8b23164456545eb92fa1ccc41587ce8bcf1e4c4bc45e592e61ad434445e19b6636d42f083c912fd178e4be82f312f21ccc3eb45e19b6623f46da45df97fe1ae460045dd92e61acc2d0868c8bb725cc4ba86b30d1a073c35545d99a361fec68e45d78c6e067c12b85d5800a09522e9cc3d03f630ea2e8cc0d181e2ffc6008bf313ae2faa2e7c6a312e9173616889b705b50f0e1e1897a88a304cc1b44181830225c2224c1fb0df225c41e3805b05c104c6098812f12ea1be44b843b18fee1fcc4c643a98f5e1ecc1c1c44913010d9616f82fb05b50bbe4ba84e508e50bae1e0814b073d0b963b2845f0f2107ee4bb81fb0e0625c2161c9710b92023a14ec979027a05643c7429585861fec4be4285850a25ea146c36512fd0a2e12c8450827325cc3468a170d1104de2cf868481a325d42e086b30d4d033e665829d1999002e14685cd051604dc1668b5702720ea41c1800b052a0b941758b37164a2ce457282ef019e2b9c5938ab90a35033e55f8ad301a22b9459280cf158d03465708acf15be2bd458480d116390e0e1c18aef0762034c58243a98762034c1d48b09163e002c59c45cd96ea2dfa146cb93172217345c0828d170517361668b53083e10ac1eacb7516f90b361ea85cd074a2c7c16683a91615173659a83a516322c445998b2713822c921d2c2cd160e2c1417782cf85222baa166c29107062bc2148c3a50b9a173c16682cf0b960a422e7c293157917362c88acc8b972a2c02e8a8c8b6731240038c4a8b5f320c0028c848b5b25ec648824919250c166a483051a950fe66d481611b5500c60188dd307f23742018c031130116ae6f7826d1be10ebe6fb80091bf10ea61c18af5075e16441728ad087070ea42d58293070516ae2c88ace865b25ec63b8c75065a087c4bf459d8b4e))) (q (ReplayFast.packedGroup 6 0x11541454893996e336c445ccbf1113327c654488599ae327c325487b8cd2287c2e7487785b61e0c1208736885710744c0895512ed002e191842b10f62e543e78877001521ee1a9800a8f9f20445c045e19ac20ca46b1432396922d2c2f0832312e5178608d896e87f317844bd429392f20a4c23583f88f9b1f343e7897c90f334fc69e883290ef0b34053474d8e9a25f2172c97908be0b9411785e690eb0ef41cf449585061252436c5f117051fb611582350fd921a665b8cbe845b08b421047938f2625c2433c25309ce171c22e47678ece25d2431c0570071218649d894307dd217e4b782530b361e5a01cc039005d1d7e3af897890bb166c2fa47c7930224ec3e3485b940a14ca42cc5690ad62632426c97d0e1e13340fa404d8046013401740bf868a0d0c05f878889471bb423384a2909325bc47985a7093521164bc88f10bcd1bae2b486eb0a71082e10588409087179c11785ec83d30f4c0f486809083086c1034833906625e20a0c159028214ba116c22d0c7d20f627286ae90770a5c12a408792de18842d0832f140217f203ec08700f920de3108256905f361c384878b105b36546cb84b51afa360a392c7250cc906665d48199175519ee2f88b9707010bb667e8d0f1a410a464b9867b14261a02069c29101a60bb240ccca9197d18f65d4863d175520465d4818f1755203e0b68613131920162218549089e1d0c402480b88861522402c4db04ad200e4b885bf0842080430d436992fe0a344f083688eb311943ac8772900335c46c147c18f8225c23fdc7950bf11efe4b882c30b921efa3facba90c6e2eaa3f8cbd517b91fae4b889750b7a186c0ff82228fcf25c44ba85bd0d0a07fc30d41c78356095a0bccd1b02f234720dbc1c7036e18520eac66b03aa173a3f2c541037e07d23efc247048209423ebc59b04a51f5667a8cfc8fa72ea43178baa8fa325fc6bf84b50dde36146ca878a8f9f319410a8c668f9b31943878c668f130dc43c447cb97fe1b0c60047c794720f9a3e0c5c911f60b0c3dfc1250c351ede35887b682d325d435981688f73165412947b78d6e26323dacd131a491ea60ad813b0c3901f603e86068f3f349469a450581fe03d409d85048f33016438b40ad815a262a3cbc5f5027e17ea3caca1309751e4e47d82c28f2335d43c7cd851b291e3618085cc852b0a5412a478b8d2a121c25885ef07aa02441d7478986de262a3c2c6b504ad0ede1db897e8f070b5c4f382d28ef72f745f9477392f211943b7477191de179a3b7c8ef0edb179c513846c8ed713141be476988be094a1dbc36f076e0da23b3c6b509ba19aa39dc97908c6179c39d8159140a14da3afc72f0f3a11b23aec4c106f91d6e23285e70eb3056c25d475788ae0a2a3aac9750b7a1acc3424753840a075c34247518bda0504307452592fa111422184cb0a491d3e23185670a6d1d3622182570e5a18e23a5c3a705d51d264be8733124e07d23a3c97908ce23cc2f643b387660e7a3a0c82908ce133437685308e7f25f412b8443099618e21fdc92907f625f239dc159028214ca2b1c3d3036e158a26cc4d912e917ae4be89270bd51ce636f85148e6f02a405582508e6b0a2c12941698b821a120b1c96f02c6270c0b4473188b60a2a395c14d04a11c8622f828a8653217c4c0832910b225fa38fc4c90aca14d2275c9750b8213aa38ec8491096094a38dc97d09961a040e3861489b3136435a871984462874335431b9146229412b431986320c6a0f5c1eb03e6262a38bc0390156052401744f989f2260238ac1a503460942389c12d0c110c9e193832504a11c460c3818b04a90be6287837c844f0be4415897c843b0874113863e8e1f1cd44bc470d8f3e25e2349ccf91a211a3667c8d0a8d173344673464b994a32ea2d9cca5198116b62d985ac8bc7301460d45d7980a30822e9c59117dd172e5ec8bee8b5f2f645fa44ab89562f121ddc3bb174110b65c38ba0881f0eec5cd4381970e2e6a196c32d0ba6334a196c32d0b5e32f2196c32d0702103c2168c6c865b0cb465343818b960e043498c328b9716ac3468c1c8b5716ac3458c068b5716442f18bf08b2316442e58bda8b2312ac2d58bc68957108c2c88bb088470eec2118b9c877708e41dd8b8884c7209413184aa8b6f0c2441d45b58c5e066c2eb44d5909609742e2859f09a916c638685b68b13240c2da44939206124a2c3c9450f7d10d64ae892e883f257432543f192ba16c21e7c95d0b0d047e1e7811e85230a4420f42ed85222c541768589165908e614883f1086a2c5a018c23900611a5e11c86968d2b1a5434b47099b16366a383cd891b351c0e6c58d988ddf36246cc46e99ad635ea371cd6b1af11b5e69c84308d9f346469546c59a2e34aa360cd191a511afe68b8d288d7733bc68346ad99e23412355ccc719b91aa66648cde8d4f109c658432b984e0caa352cc2906551a8e5fe8c108d432fec608469f97fa304a34ecbcf17c91a6e5e88be68017002c5de442b80162eea20fcb1507e10a4620f829115d9107e5748b02875f37a41d743d59bd237b2053c0a717490d4e0538ba28017029c0058ba6859b0d4c5c540a78d360f54215841f014e0b345aa469b86a62e3a34cc35317190ebe6f583ae8963377c25840319b9e00c234bcdcd006117be6e485ee8473369c11c46959b4a08e2219cda30865) (q (ReplayFast.packedGroup 6 0x36346c788b7134518766658ccd019e20ea1e1c61d0c3601741e1827e93b317f44ebca010bf5274e1a1811b823625ca4e7c0ff02061d324e4c6db0dce2632481c90312f9271e1de836c938b110c45f84dd089d270603c834a9207240c22249bf86361d0c32349bd8112038a25cc4d7097126e66658283199926d64bd83c700b609fa4d9c5c70b2911c6238897e936304d42e185c712e225fc1e38360935f0f1c4bd4471878e11c24d6c95512ed1a8e35189fd0e3d26a62be89a788c614ba3e6c5750af6134a378cc2d0de230aa053c7cd014e26945cf40a7814e2eda4d2cba917562e5c4e98b949347363443c8d8e879b0f344bd49a18a121cc2238c97f080a11c24cec14f10c5196e32d89728a1f143c2898252933725ec02d830104fd06360c6818913152666261837c932f34046ca8d131b0a34944648904932b2e0c216896f17662ed44088b950701264e319897893230c043ef851c876707a412b43a387460eca4afc5d91a4118864b786210b4617ea4a5c97f0b9223ec31f48cf85960b8245fc44304ae1d0c3f7474792f21ca43a3485d8366257a351c4c90aca14da34fc6a30d3e2ffc6008bf717d6275c5f441b38a6606cc29847a7999633343d38978808b00e44b78259005e094c022885c8dd3252c4c046998d321ba2218c4310dd1104621888ce873b0e74208435386a62eda3e6c0a717711ba645f86e8884f22fc6bb4425884a1f342138cb292c710946574943884a32b21e6c3c912fe23ec1e68970881b250c206897487930f244bd46f192e61bc2487c4f112c51f1e00987c690070334487471b900625fa14fc71b12e5082e120829f041525ae414896a885f25dc37f842e90c7028c431498f8626082a39cc73912ed262632b84c505f111464bf840508a124ae1fd892a925b0fec49645018eca14024a2c0d7128924be02a892e90f30e3c43c46338c6625f2450c8a112e11db63b68978930f19542cd8594868308541a0442d8b5a10b206fc08901bd21ee43d8974930b23bc42149838e66239c2f6496b899a25aa4b6c4630c1925ae39989270fb125a62cd83d292cf096412948c99a6a23224b2c059005d258e12985c30c9e25723e3c32710810eae1d5836f0695194e4c087af1236194c3e3496188ce25e24afc84304ad25762cf85948a03120c280495b845a095a4abc05701c1254e0a181130c3925363a187c104ad252e1d28607121925261a2834b023605842fa4947928a094a486c31d063e0942229c973121a0f4a145c45305150b7618082dc928b0334064864f10cd24ee06f89a701c124e634c88ce926b00bc234849a925f028c0a4803885330a6414d898a9253108c25584ed10222e52163c2c70bb225f2071c0df1352038a460cd21060b23046988304906f189441b491d8cc6198412942c79a360b1c68e4919964e03cc592479f9a261e7c4644917896a134c4bf429b99960a6c6664299999a332c14c897a85370a6c4bd49158cd6286434143fb87f625ca095c97f06ea04ac1b449118ca2138c3ae490f88761daa486ca1f0a550926124897a921725d45f485df112f2fcc60447a992de119c44b4791917e1e420edcd95090d01de03b81db131517764b986ed0bb912b62568974889304c4224410981d603b4084843e8ba3303c2e88be917e516a62f388430f52095a1c5cd8d1b1e0e141c544a197fe1b0c600421f843e128208dc11b0b5225ba43cc377071a25fc12a88b510f1242669289079b2a34d46c288c9120b22fc6ba49038992095a47fc0d9136a036a267c97d057e26b415d40538df6173a021c97f0c8e286c321403392e200cc4bd897100a60f0424e8043099d0146028852091fb1b84266853091ef1f4407048798006095a434c7450cc900ce02d803290631d0c3f4482f83e20b82032c0dd00ca036211ac60f0ea208d412b419f87420eca0cdcba91756066c0cf8254894f1594253428d826a172414647d181d603b44c546e392de169c47485f4844326041fb8220843f087c4bd417f92e204a40c3817e8daf09c41bc450d86f214322f0c825106226321fcc3f9105d10be281837886470fe443c85e1198a1aa428886bf0dae1b8c3e88d751ad210bc69a8d251a263404676886919b50b361918b9712e225bc5c18811059a2e7c5d948f187f21f423c5c3f90f151a6643c86d6860b21e418245ad86461a622d5c7cd0b5910463e6841085270c8c14985ab184110963e684248d4f1f34353435386460d4a472c32305990eee14983230775029e19180a68ba70c8c14985d2865b0a4c19187cd065a339a207c2930646103a46fc293064616ac60d44ab86460a4c255442386460a4c211423986460a4c11c40d386460a4c069459186460a4c2c88bf48d3b002c34e469b80161a6a34ac3f90d2900c61fc80308d2f0fe434b443387f210ca243c3f9090d1ba62f086e8919f178437148c990f210ba218c8791a7610c2460c5e11acd22fe2f08d688e1f141c2848252842b1c3c10a897c8a03140439848bd8ba22f4c5ee48a392de0284230862511451b0e36386c304ad22e64b9864d0d6a04e210ec6610cc625c437c897f0b920874129810d058518ce3198a270c2922be05280de914f25bc2fe88a3942a12ea450c17b139e060a44ec8fb12fd226e26e87e891332c9c2b68b24912f1bb42fa489585260c8c21184ed095617c45cb445588fa) (ReplayFast.packedGroup 6 0x28ae08981430c2d286e12f82568097110c3ec40238046012a503c1130a5d274e45688b31319037e4bf80df04a524a62e380d491e31ad4359874c8bdf0fec21e834d069502ce059897687fb26041f983fd07dd02462f7809091bf0094253489593020fcc1ff868690f30fcc1fa898a8f170fec49383428e9f1d144a540b392aa02ca356ca2b14350a8e1518a430d59072652181c88e9328ac503892886570a8c521832a87f3290c1fc43238546290c19147319456281c44a471f948623c235dca430f151a2e151868a8527281c51582928d3b0a8c35d4511854614421ddca070775174e5038a2b0ba5103e503840e8c13281c51588de8957281c51584aa8847281c21140d3940e034a276ca2b09d916465158a070b21176e515869c801728ac0058bcf17cd12c652184b08123290c04844a5854633aa23dca2b17950e8e5158bc884fb0a8c67640b384fa02ca175c82908d614c214fc8290e9109f61ca839907360e5c1d1897a816702cc534897a81bf139c2e3863e816725ec4c08397072a02cc1568a6312e6133437083fb13f61eac51783910732037c1cc839507220e5c1758971016625cc26687ad13ea25e441487650e61037e05a83d312f220a451880df094a09c41808a1281bf0c042e640d592fe118c22d825709ce08b205ac13913a502ce2ed897b12f220a446d80d513020e541c8839907360e5c1e682eb10ea0efc4b8897f12e61b84266873101660a843a489d304fa02d4370842f12e102d61808863014a111c12e81a3022e18243878343016a0d1c09a88d906f20fec1fa8a5103f60a7c3e880df10f227aa13ec391072a25cc26686e110520a843a489d305520e641cb82eb12e20e6c43a897f079a09f426686e11052140c38f874f11b229443a6427d84fa0fec33c8343022e111c301825900ae00bc2358a6084fb0a844b984cd0dc220a40f483d308721294284850709ce2932059c0d511b625e44148399072a0e441cb82eb12e225cc2668731077e26041cd89fb0e9202cc23d89730dc226044ea81a3034a0fbc21783fb07ea295c180846314be218c05287d104a2148413e820688f70e5c4c089fb12e613343708395073220a41d283fb14ae118c23d830112b2173223dc4cd0dc220a4298847b04e2296a2edc973099a176c4bd4a6992e613342ed4a678282110c12b822f0c7129961a5834d07dd176e4ba89730c9a1b841ca839107320e6c1cb82eb10ea25c44bf86f9127e176c3b3894d11b2252a025c04b005d298e4c083ef13aa0e92530c53100761c3c27385c50b29297e298847b04e20b4252ec503094e14ea52dc30105a11cc6370865513ea1c3c280845b0e6214ec298805d14b303bc18080a50a41295e0f48444946710e45194a5592e21bfc4ddc483011d0b6e16989bb05b5294e21c84a494a325fc2df820513d5293e4bf85bf114a27aa526c30105421b84138870f04ba1714223859510c6015c33c802f0a4214942358a4b8afe14ba06ac391072a0e6c1cb839912f621d44bf80d510aa21a439389788f0b1acc3c24a4982360f641a14a47822e182206ac0d501ae27dc4bc49d38d020fb41fd89d281e307b407880de8247048c3044a458c060b42056c347015a02d61a180b5068d02ce4c083f307de02cc1a5432d94560a8c5038cb7065914b629685ec88fb11f43ab45d78bae0e72521ca4312fe37644a08dda948737642068dda854733841518ce10f66338a151c97d0546338a34dca2b17961a6a2e8cbf90ba129062638a33147528fe09a840d111e0da251ec955130128ee29a89ff0a7128e613883010a3928de35c81e112e905664bc829d02b228b430644a58cee1804298813d09491f5e22c87d694670f4c25286808e27045c3894a3192fa1cb44fe4a2b977e196c5e048bd92ea2fac5fb88bc945326041fb82a1074908864c0841b05420882386cccb0e1a33324f8c98113e20f92512c9051b09288e47788dc8e57053c3954a218bc616aa50fc22b046e010a50dca070be225bc0cd8919125128665ff81df1801285e0f08bd318022f7444b4a158602029416a42d98602029416c4a13855a0b42507c08d01b1282e40f883305b508e611c8a0795ca09c45734a0597be2fcc4ee4229845208cc021465b8cb625da501c28f0a6928064a18cc293fb25f441484cd0a7927ee1fb8317044227541f749f985d2029416b49f78ec21d9412949f193e20faa4fac6550cae094a11cc23901a6226458849ef91f6211c46e47778eee1de429849eb89ee28ac21049e582a2054c22342fb85f60b8c16a414d829e053422349e3873a302460f4725860a35c2378c72504ad0ece2f283b287a3045c1a1439d8de20e72195c6f10d3e2fe41958c0d0d4e308c35583d10a22250c35f8cc3127233643778ced132e1e2a2d5c6f10b55224e37883d08d4b1bc435247f18de20caa196c6f106591c261fb8311069507266be897f084e36141fc87091ae21e2c6b681c91b2901560588055005d1e464bb894f10b10db6099836c87cf260448d87af07cd1ab66548cc50fe21aa467686ad1a021afc68989391a4a1bbc46487910f151fc666288928f9321444ae47c5981a17442ef87f0837f06fc3e487c504691b0e36189728fd725d43f58a0d0fcd277e4ba86f9123a094c2e182228c8b2ea43228baa93bb302c5e985ca93b735f41a78d7e93471c142e486ae9077)))) (q (q (ReplayFast.packedGroup 6 0x20c2438cd8f09a621c444d427584ea09dc06c478f8dde1e3a553c9f70522094a552c90d14c5293e527896b888625aa551c4ed0b5d2a866878d2514dd18265e98608953f1e14341494b92fe24fc3a2885512951c164ba893f09ca1c144cfc5c910f505960b3899f02c90b3616683a2953b26541d144a599ae129254dc9050e3d2a663c48a9895172a2c604432d92e22e5c408832c953321e41a54a1789da001450b819a93872c9c07c8b2486970d2c4e183448e4b1c941fc426d87f60fdc0fa41e7875a0fd417881e704d910fe18f890d0fbe1c5a056c0eb01da02b421f495b92fe05a44ad48a3964a03ec4514a3387f60fdc5194a978dc20de254ac97512fe25c437c85c9038d2a4e4aa8980952313640b482568b3f239c399859f10dd2a3e130861c951b1e144d487b69517177c5f5458b9b1a363c269838f071a162a544c8e1007927be47389ee8b4b051c2d24a8783e203622f1c5ab00ee178a176c2ed060929ae5f58c0913ba29ac25041e197d62e0c4b78c0913ba1f2c2c7874883bf2ffc60084a103c2077c2ea4427884e361253dc90d14511c4e32787128d5b2bec5c18a7b09da00143564a6b8fea13b208cca6b0a6102b608c80ac94eb2e0c4b78971172e204453a40bf85be02fa542cb9702ea2e52541c26104a92a06611889294ff371c15149af935e25c253ecbb3074529ee57d8b8312de13b43a487d30b1d29e62da8baa94ef33542524a75870213b2539cbdf065529c6473884711b91f5e3eb8d8e94df23244fdcd2113f529862eb82a294b7232443149098dde344c4844a49982a0caa51bc4ed17bd27ee18281c8932713b42e549899a1e258666a84a519f925766658297199918de31b84a4926b1efc433492f97522eac0cd825f0c5d242648486ba922300142c741c792e2071c4bf48e99a1e2302471cc1f073923362768bdf17e5228e07e898a90cf1c6c4ad48638dde24143c7c78f0d751f5e1c6838f04a91d3e23185e68e27171c4ae432f8e66239c19746f183de0372371c92f088d165e2cb85bb0b2916960d187128b3b168436f81dd0bf6117c0ff89f507d914ae26d844e8a4f2494274c92113191386052830110c611a622382d0816702cc223439b84f2081a0dfc8e7124e17ac2b984c513ee06fa1ccc253072f13844c443958e9a0e465048524865f169443742b58c961a2a148c72710d106de4b984cb036e0a420e9c64f0ca2094a0d4c7f90c6502ce02b8521017200ba050c43f0a41018e03183bd12f5018e1cb8063035226044bb85070a1225cc26680b312de149c1ca897f056a196c05082ad0f5a10ec433859b12ea074c1e940a180c602cc4b7897312ee141c28480a1065e25c41e0897a814306a44c082b512ea068c050897a83a70fec53140c393020a844fd40a1816625bc0318271072e0e6c0d489810a4e25cc26682b50cb614ac1c88395016a25dc283850912fe139c1cc850b079a0f0452681d3060225c41ec844705aa29441a18057005e046c23480c3014217d453084e9119a1d14378452b92e6249c2ce42b5856a25c41e0897a88bb2ffc51b8c00856b018c4bb85070a1225fc2738973016625bc15a87ad087627d422cc5c508b90cbe4bf84e70c9a24fc22c42b5816625bc4bb8397072a0e440d48527065e28a44b984cd14e6074c29582b511de25e2295c4cd088a1e2c08d848b12f11186515852e88b31d3c433432f92de25cc371896083a720a44bc41a992aa25da031c063034f25544bb411f88c2159c344411d8b86165203cc96f08ce23bc0ee406f85d21d044bc4063816625bc03186e512ed018e4b981d314de2604059896f00c620cc4b086e307320e444b78961072a0e5c465849b14920b6a031c0b312de0e441ca8973099a074c32d8981065e25d4538845900c60f641a1834b023601bc03c811d023e06a40d34459865e25d4451897112e6133453780b312de0e641cb8459077a25ea22cc97f128a14ac22c85310f1a25ea197c0b312de228c4b88391072a25cc26681d30cb602d4537898107320e6c1cb89d50346232c19782b5088625ec3eb82ad05420aa42238a570c06015c33c89348faf25cc26683ef05b60fec15789930fae0f4a451c3c112f514ae4bf893f0876244412984e70e9d074e0e9882912f1074e05988e9114625cc2668981072a0e441e681d3078225ea0e9c52b055a0a840e98a7311c61e2c08d847912f114ae05988e9114625cc2668a6f072a0e641cb83cd074a0fec514852b14b625ea476c7430a91238e4b78615088a1fcc3fb8461056a14ec47188ed0af628ac4c6870112ed29ce4b9839507220f34197852b118e0fec164834a94b725bc52d82b511de25e252dc96f099a11143eb847912f11f5e3d887ad099a1f5c29883010b9914ae4b78973065e16844638a510a5523a64b883c112f5228e1de897a91371fe444d45a38cc6296a164c97f0b7e22dc4f541d392fe25bc47488a3108e08c4221897f12de22942d189eb03a60b22538c973124e169c2294a6f92b225da15ac96f0c4a118425d42af855e0ad45314a6d916a1902535c13d0a6904de2668927026d29a62e187c894b7138c4cc4a4d8a16296a40ec833103a0b5214fc4cd053d130e41487330bd90be626184e105f122164aa8976838f1f9c2c9822d038e173a31bccb7195632fc442462f8c5e18dc12b428b8516094a521cbff1811) (q (ReplayFast.packedGroup 6 0x1f7c223820704f221da06ac97701fa03520e3c057088d05ce4018397011a138c0e3897481fb25544c040d5879a25dc4bc804b12f605cc4bf80d512a21b2c07e865712e503f607e80a5009503f618089731052133432a80fd13ee2a9c11fc45b134208c629d805d01de148207ec829099a19544fb8aa711ba116c4d088e10a761e4429f85450fee113a06ac3cd12ee25e4025897b02e625fc4b78959129e254421580e301aa097407e823112ee1b844b94231846209744db80ab01521cdc22387df10ee09e418e8206846319a411883010492123c50a84e1088e02ec01581490a4210bc4b8423191ba238410289731052273c274853b08c608c206ac82913ee2a9c46e845b1342238402e80d5014a08fc4d083790dee15542ad83b1089d08fe180852101de14ec266897284631e1c39f4205899a25ca071c42b12b225ec4cc82f9011a029418080e30dc225ca071c0e301760b54558827481c72ac407141c786022a1a0b9c97502e619344b9417392fe25d42d18955130210ac4a8894f12b224fc4b782050192035c12e89b30b8e03f406f89eb045a02943348173023625d449f86e10dba14a436482310b9e0cec3ed87ca82e705cc0528249091e1b8c0e3417394e223744708173099a25ca0b9c82902e6046c41484e906761624498823f0c661f64481417382e614ea102c97f12ea168c4aa89810856256441489f7154e0a4422d89a100ba03540528669040a13344b9420592ea02944fb897f127e14ec1458777040a170427289eb0ea60c043bc4777939e1d3452e857902ee071433583010eed05ce231878702e51f662bd83b089d313a42be857b131a0ec449086328f9716243198931047d1de6077877783f60372334c2a105d21e0a06ac6e112e5012e4bc897700960f344bf85070a12139c55386d501fa25544c086d30a1610ac12e80d70a062844138882912f60c044b984cd01aa163429085bb139e0784231821c81ab13341e680fd105225fc4ba8669127e171c4d5887b0ece023406a82c912b5087610e873e8b7726440d282a113221e0c04582b70c0d16361e6805d13561532274c4cd10521d3422285750aee13a2164ca4b01c108763c3877911b9078629789cf0b19012e4bb897912fe012c42a81e1042625ca0f0c97f0096211c6b6885510ae0ca44bb89591a5a25546e3898112f210ac4bd8b8311ca029c34d847b15f608e44ca83a317c61a7c4148d7d0bb225bc6ce82c90b7625d45f588bd0d4a25cc5e984cd11fa18045ee846308b628cc5f9825314c6266417c821d0542023458884d30e9a34246798777020a1f2c2d281e112e22e5461283811126327c35684251286172c530477786020aa455984468b7725fc025897712f220a42d184e708b623f44b942c992ee1b844b940db93a6363a025c97712f225fc025829101b625cc109c82911fa116c4fa40db92f20f344bb804b11ba23844ac8955085625444a7897b01b6084c12e80fd059216ec4b942c981fa23844bf8975127e171c116897312fe25d42e3893f019a25444a78829099a23f454682c901a9084e06d8979079a25dc02588dd12fe0a444aa842b12a2253c4bd877712e623840b089811052133447e860108c6116c3c3825304b6266417c808d156a02d4519821314c60ec415086388eef25dc025897f12f20a4441489750b46094c22d88fd12e516ee4c08829099a23f430084630f0e110c31c87d905420fdc4908a6310b200f418e83010c06148413b851c80a725d42728052859313744fd40db92ee1b844b9404b92ee25e43b08765009627d44b9404b879a25dc4bc82c912aa10ac06d804b12e503f64bf85bb13d607f42ca40fb927e171c41e404b8eca1d84129825d12aa2604215882912fe1b8426688fd0b2e1ddc2318443009618e41fd82a101f6298c18e8ab681f7118c3b0897f12ea227c49f89c481b725ec1dc83cb135625bc12d85a313320be44ba808d060207c406c80db016225cc4c088290dc2180455a80fb01fa2aac43c8a6285931d943b082c913ea25ca164c66912e22554215897b12de0b244b9404b905214c43bb8463009508fe11f892a85931d943b08981105225fc37084cd11fa18043bb84631572118c52784cd0dc22604414825b0eba0e5c10e808d156a28cc531834b05420b2255cc25304ba165c221863905420fdc531831d156f180c24742c985921d3255ac301063a0c7c4868ab38c06015c06c8ab183f60de2145c70f02260a2a3b5c4e30ed52a5e6e38a96955f05240a3825093db27b450a438987120e1c12a47d78fae3632456c8ad1b1d2ab660a88e2933f25d449f86f9133d2aae1558447121a169210ec4d70ed5071e4b8897f12ea24fc37c87c1043a071a554c08d11fd2a7e60485d6951736346c788b31b1e134c3e688ad039528165458a04952f345469288c9086207241828d21152b342468749978dde336435d827d132d0a4e149839c94b7193454b466992fe25c44ba86f90f821e4c4a585c9127e2a544338661123a1374264870f020e19a436581c50a7110de1fb843714c528b63068a2d0c0908164bf8975127e17044f582050d0527ee4ba85c70c9e1a0a385c4930e15227e4bf8975127e118c22d8aa701be171c32787430fc62a7a411cd2514b513f66928cfd1192343c21889fa8463227c27e83b1104608c21c8c391139d20c649f87850886) (ReplayFast.packedGroup 6 0x110c2928a090f161ddc2f788f10c72045c1ed82230e4e111c4d88966816b2c4418080a5017a034c056cc9f05f633cc1c0847f15320e8c0ce8bdd09da242c2e584370bae250c65480ad12e21be46b687c1064625546e340ad8a4a0fec48d834b1b8e276c151408592b225ec1338ccb068e1f7c05482ab04b6327c13b89e700c6012c1da89e1078a32dc4b8896f055e0c444b985bd12ea1be432681e7170623940538bd317c2177c5ca8b9f096a17641e68d9d1ada10740058d2d10ee19a44158cf3016a000c3e087f51afe29f45ee84f5015a038404680851a12305423b849f0656371c23983d7051913d64b886f90a0a120427a8617027e1834393850f0e6902d64b9864d0a4a282447880b50dc10d1e031896f055e012c188841d022e0d1c1a78959062225bc08b834307ee33cc4b889730b7a1e2c0d489b9196e25d42ef8be9170623940538bd317c22fdc606800b0d42327c23f86ab0a222e545cf85d91b3a35b469688290a4a1fd453e8bdd121610dc4a18cc319b210fc36089391a12344c69288c9120a1c7c4aa8dc68f2305d4507899e8f0f2fcc53e8bdc8d4b1a944bb43e58cb619641f246c98d9225ca3bcc3fb1236298a2dec9750df219342de477787f6246c5324757928629fa392c8a3164d150649381a9899606a211ac7e5046a150225fc7f9097e18ca36ec6dd0a690b7605282dc8e2f258c6614713951e26e203dc1a500f51b2626686e103d116f64ba85bd0d661b22347ca0d044500f6593803d16490abe03182ae8b5f16bc502462d834a10622cfc64d0f0a1a3a1eac5c904590ebe1ea83ae8b1325dc32686f906f10c9e5f18a72855f25ec20e804b12f225dc4ac89550c5a0c9c1e688e711ba0ca44ba858905420abc3c1838300c2068c3ef82da8b1325cc13a454f8b12290a193c04b0c5a25d4202897912ee25544ac841d04921d943b088d712f627841e3897112e627d419389270b3e1f2426a81350a9d0c9e4fb825b060209d4150851d05b602c419382ae8d93088c50687548c5b25e447389770c5a0f3446e8851109e1ccc47386c88de3242c47146c99052156c2f6845b04a518b64bb8979009625cc364855a8c5718ac316898c8dc720a422d88fc8d97132c26e84fe8d931d943b0890f135d1a9e4f983a4826f25cc32a86e1026d1a960698b11085f1b84217469d81a60e0234dccc30d1b336421f46619a121a32327c4470705166604586068b2b214433085990b721652304cc9f0b4917ae046899e8b573454692419d975206745d545a58b6612942d1ccb70c95165e10387368b1b282431c458997d625d45358a1713b9156e28385a28a8b29e45d4453f975218bc5d5452985522102275c257088613fa027ca771a26013a274c97d0ce2294a270c8570caa165a212c6a5084912c63f8842488ff1a94353447b8fe21a9a1eac4b107a909f613e869c88af09f4681443f84fa34021a9c35308f5029e053847a886f309444943a3976a0e8a1ceca6712f90e6e1a58948870f29ec4c0433d84e229320dbc1b712f90cee52d89768673142c51c4337820a273a189c0c710050be600887c6853f0c7c2d241e78826079a145c84b0e2509e63278a6884eb0a7c4be415993d625fa09ec13d02b1082e189820a831b017419c40e982360cf203bc05d066d01b608d833a809f349467e88c91a1e24146908724807f00fc074818b009e01b2025c07712ee012c28440e38d8224e407140fd972e2a14554899e816f18242d5404b92ee01dc369897f12f22564215897b031a09c407e804b016e25dc03b8506816f058c06b825d0b1a02dc4bb80770a0502de05b83010fbe148416a80ba840b0ba42f5418d92e625d44bf897712f201dc326804b127e0f344ac827101fa25ec21586d30cd2141c273816301ae171c4d980df0b9e1a1433c87db0cee18ca0b1c4e7154d03ae37c879281c733f468a8d250d2629ba06ac90d086d02f615089f880ef25cc4b7897712f225fc06a88531302211c025842b03ce256469688d7118a25444a7897b01c60ee41e589ab1b8e35b41948cb71afa17645c188e5014e11ec34d8d9d01d6139c12c82050b4a09e45558437182a09d40d280b714c606d43c18cf31a120f9444a847d07f6332c41582e303d62f4c2928c9f00ee06344c58be10202079405e84d302c60cac0b882cd17b908164c08d2d1b8e35b42ec8b8311ca029c23d869b12ea2fa449f85df0d420a2c4ba864d127e11f427286fb00a613ac3358a9110e6220c221820485172c4405280d30cd2327c4ca8cf307462f8c5fb8c0d0d4a1a9c6848bd3182a2f74611890b1126307c4a1839d054621c43ab845702761db211fc7d10de2262a102c72d0c8205ce3ce879b0f6d03ae32b80a502e502b607580ed0fa202b443c8387069505ce063817281c7038c4b9420392ea198c27186f90959038e4bb897112fe03544bd897900960f3446288d7040625dc025865701c5080e2738203051608fc0528301040a1b82145c97112fe25d44cf893f0c9a1be42e482c309ba1f9c083894d04ae1db411b865c80a303a4028423f89ce25c452a887f110616fc40542059052081411f426f8b8e014a05bc301014a0aac0d2807b0f06173405b82770a41080e23f8756836b099c13785cc817b02f405c8607036a080a13cc9ab087e16943ef8717155609441cd85cc84eb02a405589b70e6e))) (q (q (ReplayFast.packedGroup 6 0x25e422f872108aa1db42aa81f2806b0ccc18488ef0c8e0be40a8897f0002081c13d803486670e7c199845105222a9c01a825d04f6165a34dc979046a1154292411f8dca140c4148467023e1a8c0ee825711b6210a332c11b0221194e39386530cc900d61cb86df154e217c4c3859b100a04d42fd8933006a2282345c9730b4217ec0ff83ec8cf725cc12283c112f223bc2e989e5055225d432686fb0dbe19ec022851306f119ee4bc87270cca087c4cd423592f208d4292872710bd18b64b9862d07ae0ab42e9462d8a061d044bc42f985f218b40a846758326095201bc7f30886119401b41918322262a339c305131234820f9c7ed04ad002620581f30011194e434821f08e1191e10a897911de25e4414846711b617b22f7c65512d1163629284430b190e6619a836a808b0ab41cb815304ba111c39b80590089054e21d839882a3054c0a8430d826a182c17040ed81da0c3201bc0370975174e122878c8b47168c34545af880a0db22a9cbdd112e238a29ec42d14fa19ec1d1452d81ce26f2294c97f02520dd41b44505915a363226cc301148905460a8825088e725e423388ef13ee17b2230cbd317ba16bc4b943d7883a25544c043ad981210da1c4c8290a590c9e5938b2501f224641c48724821b191c50e84f680a7014c4ba810d12e509be4ba893f04dd08964a1869a810b20cc16d405388c20f5c1248053075a0ab41e68977010a25cc4bd83c7067a25e44ba897f127e1ec41128765064e27dc06f87e113f50f5e0298979105202144bd83c712fe11841eb83cd12ee25d44b986e1099a03f43d687b1127e10ec06f84e70e861f8446e8951129e27ec4708a8c864f1ad4359897f127e1ec441486e311fa24a421d41b588c6159c29940fd8a121b8a029c3ad08c20ab41eb83cd010a014c4bd83c712fe03f43d5846081fb25e4538824906021732062c5030675014e4bc808500a60f1c4bd405388e60eb423082ad014a0bf41eb848f12de079c69689771226371c4ba808512e619346b68d9d12fe35f468485d9145e1eb449f897b13560ee41e581b5060219a43c18c9f199633cc4158cb7182a031437d84e500a613640b484770b8e10ec287847d06f2095c33a867309e903164ba85df12de20445c188e5014e002c5888791047e03f40698a75018a2e7c1c58a7d064d13d6396853c88ef1c644ba44738f561186042804b078e25ea1ebc085078225ea1e4c4630a650eb64ba865312e50d3e51789fc869b336413e404b80c6012a05ac9730ba602d2086c41d0ca502d62ef8a20810b02144ba89770c9a25ca042c085016a25c44bf890112ea25dc37c85c90f261f043d8893f0fd612b426e81ab0fc2095c273865d021a041c11b88c50ed906ae4b8897512fe17243df809f8b9e1a140d5809e816b0d3c20e897712ea02d43268972851b25e4399882912f2239c46e85ed08b613c20cec9f7091e097430140b5869e0c444b98cb71a1202143d58d2d12e225d44bb86f912f60ef41e487eb0f5a28bc2ec8d9d075a371c64f8979069e0ab45ca8b8312de02d44ba897312e21be413c83b4816b35b4146819d19e602d46b68be917062394053800b12ea25cc2ef86a117a62f845fb8c0d08fe1aac67985110d7e24e45ca8b9f12e225bc1ab834d081a1c7c1a58767120a0fec4648d251a2610fc66c8cc3128610dc4858bdd14fa14fc51840b587de0fec05a893f0f8228c43b38256876b1c3c19d42fd85c60bf416b43ad8f5e02121a7c0850f5e26021a3c61d04be26e2191c2e30f110abe47180ad97ba242a042c34f12ea25dc042864d12e502164b8897512ee1be41e487eb12e625dc4ba855b12de0d1c4c082af12f220a44b886f9083a0a341e486e1010a133419d833706461424478873f0e9a1c9c056434f80c6012a1a3c95512ed0c8e231846085df27dc2a942a3888618d41d8428d86220a841fb84f9069a0d2a113c2410a51027e210822d0ea6095a042c955055e018c025896f010a25e44bd8cf312b234b464f83ad013e17646ce841d196e0f34188897112ea1be432685bd033a0f145ca8d6d170625bc11380b506020294146419d92ea3334067870d137214143c2825f09ba0672146c97112ea1be4188834f133e1e4c1a5808d00ba0fcc47b4227972a25c44ba870509ca02d466680cf0e1a26e4282878504be06763b38223093e28fa05acbe911ca029c00589750bbe1a846e38b9f182a1a9423d83810d560e8c2888be317ee303454089431986336421f86c112721c7c48288c91a4a342468940ad89ba277a042c97712f225c4031896f055e012c18889730b7a079c4ba85df17d22e0c47280a717a62f845fb8c0d00161a845ca8b9f096a17646ce8d6d083a021412487630eca1d844bd8cb71a5a0f141da8d09015a342418885291a5a25c42de89750df219340f385d91ada0e5c38284e504a6277c12e85c30d6a1cdc17789b90cd20bec6e38cf31532067453e8bdd121610dc21286ab0a221afc49c871f120a23246928d13087e33646618963182a238a056cb110602029405e80d30bee02b2042c95912de1074157806300962e0c4728b95173e2fa4053800b12ea0c444b985df0d422f4c5f08bf7181a02144bd83b5078a25c42de81e7096a17641e68d9d1ada34b468480b5044e285205ac0b513c225c418889730b7a25d437c864d072e1394052866909ea) (ReplayFast.packedGroup 6 0x121641484848d8f1c9c4fa463d898e28ea2ebc7810efe17d229ec9190c7a24440cc4195832a262a22cc65510ae1162149c71f17a6172c11c853d08c225cc2eb829308ba128400281988bdf17bc4b9412388b6260a08ac11502450dfe538897886f725bc36f8848821304241bd837f0fa116d65d58ba917fe300422e86c70b690f561ea897e8f6f169c2fa47ad94421e6622e87988f5333f43898a768f37103449b89f08f33177c25089750006286412a46cb92e21204312844089ff1e1422186cb04ad132e26584fe806700cc4bd429190aa0a420c0c971030226ac0c147918c7a286c0cc410d821a25fa056c97317a602b23bbc65b0cb20e0a3b9c9750b861be43c2868e84d7249c35b880d117609aa3b5c96f106e1fea3adc02700060a52107c43b12d5057e0af820e8ea725cc26388b88633094418c8a46846f26041fb8311046d1aee150897c825725fc20283110255165e67e8d150d9e24e437785970d751cfe18286618cc2348a16ec41b048a0b72353c9810d4e0faa39ac311041f095424f820e8e631f3406d4725801225ba16ec2a105b91c862608a3a8c8f25e4323860e8e3f1cc43a4896e881b10344a0897e8acb140c26488290aca1b6623386e50a75192636c85708bfb094c241873486a70d4c5d480a711ca2e0c5c089d11755063e4b8896f031e19222c6c98112fa0a843de4037806e25ba0dfc1bf12f913a633c84e889e717f44bc43a181920e8201ac03512dd12ae2c6897c85270a4c25584f28ab312ac2ac449581ee1252345c68b12dd06de0db896e876b0ed44bb4389871225e2197c927065d1c6618b832906222274511442f885e25da385c7b10ed512fe25f897c835306a44be45418a8225f2382c95912ed0a463d68290854f24544ba407f854e01fa13fc24904fd1a3e4ba868f0d0912260fd84888dc7091c3cc424b84962672113c325044d156e3d8855a872f1ec41cb4295852a346a29ec53d1539005e00d801703311b76010801d033115a62b486dc8adf35b454d4409881215ba130c261004d1a8e48f89231319098e3fe883504c50dae4bf836b13960d9a34dc3170e951a2618c874a89df25bc477846709dd10a6214870b00ed19964b788ef0cc9083e107834a852b347416382948cf7040c07f897f11f626fa2f2c5e512e50f064bd82450782266a33ac96f0ccb166c3d446538602016c032464793fe11b22f2c4c70bc918b63b289a0845708ac119860e8bfb095c141874e818b03144bb45fb92e207ec09a896f00a60b4e16985f9939a05ea29ac6e10a6614d423184c7063517ce17482d880ff01fc03d427f843e09fa2e9c3d712ed16764ba87b70c9a11da2cbcd951b0a24144648539952a349a15cc6890a7214cc1478833057107ce0f987e88b231ffc403898c868725fc1a182548ab313cc4714555925e02da111c24304450f961d383d0874317143dc423787422602115c22b046e190a185c3e50f360c2a0b9c9730d0205cc1d9454b97ba22f45fc87c4832718a40c989708a3309243b1851c80bf20ac4bc4047808e017c16844f3847216b45cf8a7d17be164450289728933119c47985fe85bb0ba416e437d8cae0df224ac0ff08c6297206dc0db1b190a1e0458a8682cb05944b7419b92f60a044f48286822325bc25b81111392275a088c96f096e04420cccba91756066c4b785f112e2066433a4489811a156406c44798dc225ca172c2e504ad114612283388833119445343e58f6e1e7418543a1880a12221a1c49f04320daa199c46709750c3641982da85f3106c2e941638876058a179c9c10685024e24e809304fd0b4e0fd830c84f7144435f423583f20b3a111c99d04a107ce10f8498836f1d6c4bc418588060c1c167415d906e187a096c6250bf1002600489551301047e48d8524822327242fe400992b2002201bc7f7006d00d62ce89728013255418b811f03e609141eb88d311b2236c1e089e5055a232c01a830100b6029450a89790bee044401a81f3048a0f5c50a80a505f60bc446d83c113ca0e7c465830100b6002436f897280130e840db897500120bcc1f9823e82230544111897503e2148405c8055088e04b40d185f3030a04440ae8629023617ec36f8972823f047c372824507ae236c465830104e220743a5897908ce11e42f6872709e61c3a0dbc245060225cc05289e500b619340db81fb0892037422380b900a9088e4bf8979127e0b4c31f85c10a320a0c11a41b7878209144f2839f07421d2c1788979060202942fb82a1055a016c4b9868b04f61fe426581b707f60bcc4ba876709ba1ad411184ff147e03bc1b880dd03f208fa179c0a5080a148434380b90346015422342d3927e226a13dc979092a08d630787730a9507ce12283d706020b4413885d312e61d044bc4151843e266a01ac9550069047e4bc874112e500d618b8034808b110c4768256806b09141eb897911de1d2c08f89730dbe09141eb874b12f223bc31688db11b219ec01a82a913ca194c022825908be111c2fa81a30cc900d61eb862d11b6253c46c89510cf625cc1cb86df048a1d2c4bc88ef0b9a0c2401a865b0caa0f9436a8419081225fc553845f08aa07744024035818625e44b987790352298c12285cd06120e5c36f874b078223bc323868b006a0e5c13885130f060bcc11a403586f207ec37f869b1056208416980a9006a)) (q (ReplayFast.packedGroup 6 0x25e2385c81d05990a463b082908ca3194438546c381ee1b0a42ac98115560daa429c5a706361ccc493886e8bff10f429245a1906e16842ff484b899a1b623dbc96f0dbe1eda26fc69f09bd12c654084b089bf137c258483d81a616b240bc817181919164ba8be90bbe1fea250c45d002e191425044e589ca24fc4d1481797d62fda401c9770f3f1bec062430f803e008400d840d127e0d0a084c97f061e0422016c02d04a9078e09781e28adf35b436089390f3e15ba3f3c96f12f2129427787ff04ad1efe4ec896e8f770c041434793858e1f5a3c0c10f140d0b2e16583cd12e205ec4e6878085a725c40fd813505a51e2e14f87de8e5725c423785c50c360494433439f874e1cac1cf4097812e0d223a5c0570a411c963a587248ee302342e385ce850f016c1434661945a25e2209c41305ce0b5a2eac919138617542c743d1848e1f7c48683d08c9720cc40b82d68bf31a4c4af43198e560c6203ac971078e04cc03a81f100b617e21ccccf50d261982103c399040d04f64bc8463027a14ba252c467036501064bc89f70ee100b601680410a410f163dd8980823b094c2cd811c860f129465b864a859f0c1c1e282ce80eb25c402d83c700e911c64bf821b08e10af615e82bb10660854306453790b614da3bfc65b085e25ca361c1050d851d2615687af07491ab64bc88290ffd1aa62fc82e08d4b02b464f89428c2720d430945618abe15840474639930625e22f6c2150bd914364bd83010fcd13b64b88b950be2202a26fc54b15011186473872909bd075e10081d70c31105e4198782870307c4401436b8e2a0e0a098c1350262023a130c261052905563bf8d1a821325fc10c837306d502b63548cb71985027e5e9854a801b00344ac8976801b02b458880d3153a118453a800d1706027c0aa897a813f2e54084838109da1ab43fa8973014a25dc37c897f0f2601744bd830102ae027a1efc55b02c505564b980ad1622034c54e897708c229d402d8301170625bc006865b0dc205541808849014a1b8c406844704821074168415595f61d245938b251232270c2bf81550df21b5c0ab809e835b0c040528468813f25dc4bf85c90df21b8447d865b0b12142428384e7127e027a0abc1bb038203620aac9750942154a056c0ad12ee1bec281865b12e61b841bc40ad8cb625cc0aa80ad12ee140c4b986e10cb61bfc1bc40ad92ea25bc53a81a5034625c411c80ad15f505562308a9d0d4a0b32084c973170625bc54e83810aa616d427640ad92ee25641eb80a512f60c04234400d801a25ea051c239070100e63c58638801b196c4b9800d153a1a94166400d982a238c01c896f015a1efc051800d12b225da006c0a512e6196c01c86a5182a238c0568bd317ba06b40d28461014601cc0068b8312de0c043ef897902aa0c040d2840500e6052402d83c703e211a438a80e50826105c10d810906d905565ca838109da2ea43e987f502aa055c286883d12fa0f7c15685f70a4a1e2c255483d883a17323dfc97100b60f1c09981f10bf1143615085f281472f4c4b98c1511c625dc5c1896f0cb62bec3708239153a11840568bdd14ea06b42178b110e921ab45938b251232270c1c0857f09422e542a9805b03e21be4286830101b100e64b9803901a62c4432d80a312ea25dc28186e112f60de40fd86ff12e2016c09987be814700e40698b110cb6028c4bb85030ff9112e185813881471b844bb4039970625bc54e846114ea20f45ca838110962c4435688530072091c4bd40398146112c01c4853953a25dc2308a75170620f45ca838109da25cc4b785b50aa62124406897b0482107437c8447067a0cea425ca9d08c229d44b9884a8f1708543c5484b8cb610ba424c00f002a203241eca9d107a305405688e2881310242f244698fbe1b8c234483d953a118453a89771706196c4b98bd3182a2f7447181ad0dc210bc588883d153a118453a81f1182a238c5e98bdd035a196c4b9842f105e25ea41ecafb0e3e2c9c5928919138615fc25085530df21b5c41e830112f520f60f880d900b625ea417c05b10570c0447f481d8d4a2a72382c97d07bb0a8427c407592e204cc417400d8e0a2074008800d07c20f7403a882b0fbe25ea415c4d912f5154e5f58bd3182a154a2a7c54f11c5207618e881c8ec709243b1878d12f514d60e68534903b196c4068973153a1a94166480d955a1c54056480b973e29f2402cc15150106b60e081ad17d62ffc44b480392162ab2230c461182a238a17ac3d705e917ce3ef85f28cbb007c010801b07ee1cd2314c10912750c8e178832283430684314896e8c8725fc3218a350cb91ffe4bc846713091ff64bb86fb06f101e64bc876312de25e447780788ff72fdc606433391de0cca03cc979103e119c03c81b710b91fc60ad861e86ff09141bf47918c8a1e4215cc4670571048609081828a77133429d47ed894e18f21aac329026a0d5432147eb8bc206d23e4c7c912fd14ae221852b04ad18f6370863c8fcf25ec10d89b48fcb085402547bf8f7e25c23f0c2530e52191a3edc72f0c8d1f664aa89808ea71b843a947cb84ae1e1426e86ae8f9317044bf88a5108e190a3e3c97100b61f164b8812f0f7f0f1c170464f8c9e26023dec55b01bd130e261897886ff09241bf4781879a233a3bfc5911a39159e2b384630571128650c85d50941) (ReplayFast.packedGroup 6 0x974270844703c20e8c02a41278c6a05f2016c3cd0596024c24e8127005918fe112856e8c7714a41a146358e22180c32944998d2204e2186c33d06190c0e5f58bf3093210da0aac155004d08d62008303046914f63218135059514c638b824e8943278c25087b6895f32a425744cf9952133a186c30d0a6101966be8cf31ada3424500868d1a26349403288c914ee241465f878f195236346c789e3071a22d43cc442d946e14f42164125824a043c25d41959a36347413082c505820652119ca370465188651b8aa282ab18ec0aa455d8aba2c42309c39702c516c627082568b4f04cc1e386a88b2f25bc2d3848a8afb163c05a453b922e2a2c31e453992aa2602272c79d11c223d4454865e899f15bc257c871113d02e641480b8830f36346c78505122e22cc3f54121830e0482234cd8d1b1e141423488b30bc112b6138870f0c961d1a24ccbd3132511e667a859688d3036c26984c70aee1b6221fcca9119221c445041138226043c05c44198af218f21f8c5a709310f2608983c886bf1bf4185435986b20d7c35443d192aa371a1e0c6fd0de6149a149cb1101a62f4c5ee8bf312e60a4c54f89c303bd0e862cd83a0802b2e544b88897081e00521a0cc010cce25ca032c97d19e6176467e8aa0805b019401642bf8836030a15cc095068909fe6928539058e1ea212dc7cd122e15f406d424f911610fa119cbf30f6d084608d87be833325bc4798621106e106412b410992fe0ef40844175857e133c15d828f10661b842984171993e16cc2d2843f0b2d047e08f897c82df24640cc416d8dca0ae20b5c6e10e4105963228bd50a9503a61f880e882bb07ec1bc40b98dc214ea025c97f11f6172449f88b911761394025815d117222ec025895109ca25fc2e4894f11ae231405c897282bb08b43c28972817325fc49f897906161e143a186430466191a036c3f714c5012e1eb895512a225644bc88b9117613944bf893f0b9223ec37c8981129e03dc07a80ff0f821fc402580a50cd225f4180815d0df225fc47d85c911760f5c4aa895912f222e4259830100962604052866912fa1fc43e0893f12961204087806d0c7e087c1e0816504921d8c13f82d505560f2c1dc817502e20bc444d882f01ba023405c84ad005e055c486889482bb187c0ae8211027e050c31a816d12de01b4210824f131a15c4309866912fa25fc47d89790ae21f74407863f0fc612b414f87bb08d1059647d84b30602288c46e896f02c2096c2568203011a1ee406c811b02de05ac0b2425b8f760a7c0d6406d91ae23143b6404b92f225644aa898107ae214c025841710521aea025c8b91176214c4bc84630df225fc47d85c90fe213944a587dd0096044c03685070d9a1ee4297867712e501b64bc84630a6e25ca025c3d712a225644bc88b9117613944bf85c90df223ec30f821101ea03fc0ae893f0fe2118c3ee8421049e198410a8301129e01b4025837f095d01b64bf85c901ea03fc47d86f902ba25bc30f814307ae25544a8895912f222e445d84e50422118c3f88661042a0c0407b894b1302253c127804b12fa0d041fb851d0a321cf42f388450b6223141e8825b0f7201b423c86770a5d214e37c8271067625ca3eec8d7118a179a025c635131a050c37c897f11f617243f887c101ee24fc4a5855b101e037c12988350fc61f7412e84ad00961eec3ef81508fe304ec3f844e592fe24fc2e488fb0df2164c35784e5011a138c26e84e7060212cc42981f101b21b5c37089728967017425948bb8192252c37c870f067625ca45cc64d12e51d4e3a989728a2b09c428a486b9366094a432c86510d6183a341c52f02ee0a9a043c96f0dbe021a2fcc83305a911b665585b28733043c23643678bf20e621b1c97f06c627cc1b3466b8b96264c48c854485a719ac15382d30d0522b64dc89788c3b18744bd48a7913a09f2451c23909da2e0a44bcb95112d22866928d13113f10fc44eccb7197d219e2e58a20850b0a144f3828080a30c04028450d993e21a434685a501c511ae0588956802b28dc436842c802725ec00a80130fbe14321d1c46b12f108e611c8a7d0746269405146a98d5225c23dbcbd312e6278c43385df17d6264a019c97b12e2194c01944a394fa1f3c06942e985d220cc251462b93261f3c2e544b380b6023a151c7f70c560a8a121c96f11e61eda0f6ca810d49076642d88bc83a325ec12184b304a102260f681d9011207423dbc45f0f6d226e171823e875b2fcc1d640d381a629f41d189a50d39225e41e8b9f074613b45c1869c912725f413ac733124e0d3c13a488396221e7a26fc5db09bd12c638f885b0d3e1914258487f8e3e216c34f88bd09610eee41e83ba887f336c21f445799b6115a13eccdb04f921ce66c8456815b258c056487192c63312437c943015921a64a18cc4886f302c21b48679816238a1a9c35317c121761a98be280170d4c00540a7814e2f8242dc0a717c51c7e053800a8b971c7c2e5442d8e3e2f7a11cc239085916b611c85ac81a7034c2164853926a25fa0dfc2e9037d20c647988528b4304042d0472b8e5625fa274c6b310610dae33b84e883a70dac4c0411d83a604723b9c6550ee517f628785fc8743035c1d042cb91f60b2a098c12f026121664ac8976890b12144bc41e392aa26020a3c14703c512e63d884b8903b25544bb446188c2))))) (q (q (q (ReplayFast.packedGroup 6 0x150c60a855d107a2e5c5cf84a303b22a0443f86a5008e2604150806f0dc619a4054863480df01740fd861100661bec4ba897b1a1225e465b895507ae25644a8894f0da61bdc2a18c150aba20f45cb8b9f09460764540887f0d4a011c2d3881117d6226469686e115f618f451d840f099a28dc67a8bf30a221edc38b824f1a2601dc03780c31b3901be57d840f0f6e32dc3708a3b099a33d45408717049e1a942888d130d9e18f467a8afb13020a846e38cb712f60fdc531833102da2e0c05b8c9f195618dc2d98cfd04fe343c464843103920c14690806f06cd01de3678899172e2bec2078811107a2e7c2518a3717e61edc67a8981054225ec65b8d6d057e061c49c8d9d02ba232413f8cbf1952327a032c97d19e6133441485d9022609d428886d90d7e35b45c189390d3a28dc5f987b70e2e093c6898d25119224140328d9d048a1a6a032c97d04ea17646be878f0b16033c0328c9e80df0b1c38982b4808f34b46e389810dc225bc277859708ce23bc6b680b9097604944be8cf502aa11a415082bf07ee14446ce8a630d7e0c4418e831f127235f43c7890511923494689805308ce02e467a863d115a011a029c7370cd1011e3468c9f140100ce4ac86d312a20f5c4aa898112f625e430881fb0602011c12288db1196014c0a58033015e02c4344405392f6091418086110dc225bc0748125001202944be82a114161f9a023c97b12b20c0460a8d2d0da6253c4a883d712aa371c65b89791a1218445cb800b0aba20f45cf84a310ba1a7c0fd805d1b3a011c05280af15f60b44408818f1b3a011c1688959014a02c4057897b182a34b4369895107ae25544c08cb712f234240fd86e10542327c02987df04ba1aec4ba85df0de6072c67a806f06fe0b2c038838680df18440fd87df00ba090455787c51afa04846e38b970aba20f45cf84a310ba002c6b6838700e22f4c354818317ba099c0c58ccb052a0cac6c68d8f0a0a162c45985e080a725e44ac8d9d008e029402e81fb0c220b444bd83010cce15746848955015e02c437086d313020a841eb8a0b079201dc24683cf00a6026c4ba828b039632dc64f8c15172e20f45cf84a310ba19145408a0100161a7c23d86a50de62fa4249883f0922161c408894f12a20fdc1c3816b01be073403740df804e0a2c49f8981193e2bec6ce8d2d1b8e32dc6848cf5041a211c4c082a112f60c0450586e108ce0fc42308a5f0a6e130402084730b1a0bbc11d823d042a0f342db898d02ea054406f420d8a222e0c00686bf1952093c65f8d1301f105ae423830114161b84299816b020e0bbc12982cb000201c426c418f92fa33cc41485d9022609d43a0860100ee35b45c1820d1516123434e8429083e28dc0e585d104ba138454087df088610943528667031e14446be8b250d7e156449c8717049e24220e5c0fd07bd01be49f88470b821f24037815881f33424013857d09f903ce4ba893f01a21f2427184fa81bf201c3f7409b92aa260415083d7016202bc31a406f879a0542029c95913020a841eb897b0602282c16d81fb0cce30545cb800b107a2e7c251885d0d3e327c23d8d2d0da6253c4a88cb707ee24341c3863507de25d45f48645081a1bcc54086a51402026c03782910566180407e8651069617ec02983df09ce054427080df0c86230c46888f5045622cc0e58256813726041fb8d6d0cce35f464f881115f6371c65b897b172e33d428882d314161b842338945094a297c29b828f09820104239823b042a08bc2c282bb0736095c07980f901362a0a169cb83001a32a41278cbf1a261b3c49c82d3020218f42be8a8b08f10b4e269827f11920572168c959014a2bec05880af12f6305469686d3129e25441eb89551b8e260465b89791a1218445cb800b0aba20f45cf84a310ba1a7c0fd86e100ba25bc5c084ef0b2e119c47787410d3a10b46b68125097625f467a85d107ee2434013820905420e1c5408a6307de11a464f84250d4a28043788511049e1afc68989391a4a2324482878f1afa0f1c009835d05c201cc301404792f6256418086d312a20f5c4aa898112f218440fd805d0912037406c80e9008e0b4460a8611172e002c2ae883d173e128c42e869f12b225ec4bc895513020f5c369830100ba12240fd80dd01b225440748047193e11ec12488110ca634b44a78cb71a121b84150869113f2105c4ba86450792106449f8a810e26134c06886a514020d3401382570d7e1ffc5c1869d146e1bc46548cbf14ee115c6898d25119210c40ae88e706fe1cbc1e6864706be0b4a168c97d099a20a40898077091a1b3420f8975127e0344221818f017603bc16b84ff055a0cda0c7c6f312fa20a420c87410c02095c0c78583146213941e0415d9b8e35b4482878f1afa0f1c27c835d0d51011e023849705a2147416a8a13055225f405d875d155e03f40be40e983f601744bd830101ba1b844b7846711de049425d820908521c8412487110b2e19944b7897b0e820c0405284ef091625c403b815d091a1934074415d92de1b94277882911de016c35681b704ae159426486d901de057406e471192fa0a844fc87108e43147416a897d01761d02388c4170fcd1b363dd878a8bc317841e446bb848e18d2348c9810542091c3dd86348ccf0d644da457d94ee18dc386857c8c6b26041fb8aa482fb25f426686e102c6) (q (ReplayFast.packedGroup 6 0x2554283850912ea1934370805d12f619a420b830101f20a0414180770516239c3f040778696085403b81750c1a0584475818d0a3e0d24246811b086a114c337824d1259038e05c803312ea19343708378817325f41508053080a255427c405387ae02e4283850900a625fc07189810cb211344c0893707cd038e0be8975017225fc4bc8053030e25bc071812912f5038e0be80b90a0625fc4bc805312ea061c5c1896f0a1620a426680330dc2062c270828b0b8e35b44ba85df162220f438f8be90d42034c42d8645193e11fc4bd8301196e3674408864d1a5a25fc1e8827100ba34242ec893f00961d9c2e78b97115a023460a8bd30d3a1aac06c8a8117ba264c500838114420d3465486370b660ad435f845701c624e46898cf303920a844fc8780831702e40be897f12f2014c4ba850907bd061e28385090522251a0bec97f00ba02e44bc805312f605c6281827103e20c0406e850304e2142c3dd83010a0e1424414816304ba19942dd81ad0fbe0cf450982a9155e05f205cc0b9006625d432681708173014c4bc897b12fe00cc370805d0522061c1bc89f5020e02e42a38a58830f00cc4bf805312f21b84148821306f105b655187b682d3207c20b41259afa25fc456883b132d03e64ba86e112de13bc47784670ffe05b43c2825708ee131c0bb852e80a70f5c02940f3860e33f203fc07f0be5035e5cf84a280a7014c283865700661b841bc40af92ea24fc0b44053947a035c079897b12b225f44bc86e105420c7418f859700a6196c3268975015e140c0c3405392fa2564079831d12f60c7c0298afb0b5a1c7c06b8979062e165c40888e71b3a0a8465b8d2d1a1233d44bf80330dc2063c4ba8be9033a177c145893f14e206bc35081690ece23ec4f388ad172e327c5cf8a7d10ba191423f86ab0a2225546e38c15076a0de40628a810e5209c432584ad162228043a88b830d3a1a340138a371a261b04378881901f103ce4be81cb041a25f41508cb712f6035c4ac8d2d1a1233d44bc897f006604946ce818b031e083c473881112ea2fa413885030a120f444aa833d0bbe0a2c49f8669082e2c441298a29049203cc3b38afb02da20f43a3894b001a327c38588ad004e1c7c5c18b97182a32a442e809f100a1a8423d8871113e32fc352834d1a261b0407c420f80661b841bc420d92aa26020e5c65b0cb228a2092c0330dc2072a06bc0d70daa035c4ac81250cb625f432c8981054228a418f831d0c9a25d4370897b030e02ba092c0d70caa25e432d897d0cb208844fb897f13020a84514831f063a36746e3864d17d625d46b689591a5a342467a8d7d0dc225bc5c0848b09de23bc38c88e50cda0d040928951129e30545cb871f17a625ec65b8027173e1a841a987fb1502109435285110d7e24e4106846709b2279c123812105d221dc51d86eb0ad6237a106cd8f0f1e24144648d251a2607345008c9e83c7040c3f641878c0626441508603082e061a0e6c68d049e1c344ae89e30f221e1a06bc6e1006625f406b897b039711441bc41718dc20de206bc1e312f6063c4bf803312ea24fc0b48767115a177c65b8d9d1ada25646968d0919ea25f46be86e1054205c406480d710ae09bc4a285c710d62c445c1868f06021b5c05e883d01a619dc5e98417193e1c7c42d878107a22f7401384d3149105c64be82a112f6063c4bf803312ea24fc0b48767115a177c5f48cb712b2062c4088d9d1ada34b46848cf512f235f40d789e7193e072c138850307a21c3c32586691622252c57d883d172e1c7c5cf86a114fa216c322847f0d56144460a8a8114021a3468986cf1272072407f80030276118c2c78041170602d42ac8cab056a05c43c9850c83971b841bc41c99afa25fc01384d3104506be370833906f1063e0c7897d12b2062c14f82a100661b840d78241015e140c1bc41af92fa00cc370833906f1063e4aa8980831725e44bf80330dc225bc33284ef11de04944aa8981031626041fb82a114c60c7418f897b031e091c090850306f1063e19c8378831725d449f876704ae25ec15086e1076a0de43918271082e11ca0c3c08b00fe151c501860682eb04ec4b6416d82761d3a0b5cbeb046505763718aaa82ab077c40b414b927a06ba09bca37060504a6122841b0d35048630187bb04a100ce3688032823f04dc364820e81d325f44148215069e213206fc5110c7d033e02484d8815f180c36684d880930c043ef80af0091026e67a868c80ef0854323406f88761c9c255404980920362032c97d0f5e047a019c955130225ec4bc861103f601741eb86d3006625fc03285430df625d42d3840512de119c05c870480cb25ec019897f078e30544ac8d2d0da625441eb89551b8e260465b89791a1218445cb855d107a2e7c251885d03f60174180801300ca169c3548645096204a40978c9f1502180c50086a50ca6036430e834d00de180c4bd89810542264402483f70d4d01be4be8cf30bb209d4346856f0622011c6ce4065930225ec0fd896f01d2029405780b10c061d043e3897d00e60e1a023c2450e4900ce60a89591a5a1b4c4a7895107ae25546e38981196e25ec4bc8d090aba18445cb883d173e128c0fd805d00661bdc2a186fb12ea2fac0ec887f15021a9402388110b4e019430880330df625d44bd8d0912f232dc4aa83d712b225444a786d30dee) (ReplayFast.packedGroup 6 0x184c13a40ed864a00fc2b2405991de1d6201bc979083a034401b896f080a0c444aa897b078e05743718a6303a609040764037883a0c9401f800f12aa03444bd83c7080a0c4402c831112aa01b44a7897b001223bc36f8291080a25443d982a902ba00d401b812f02660964289876508fa1c5421e81a9008a220444388dc82670e5c27389870c2501661c18a6300b2068c0d287df01da1cda02cc325007e003c4aa80d112f60f1c20283110706298c3c184170346069417187df0b9a0bfc02c86e301da215202cc3110eee1de44aa806d129e25ec00483c711de1b7c1cb829112a200d401b81ad0622255453183f507fa1ddc4bd83c70dbe0e5c099836f0f120cd40f5822703a6096402c84e70c26166c1d087bf032e05ea0d6c5af043e086c0e9825909ce184c42f859b130e17bc29282e90bea21f444687c30c821dd446e412f911e22442a440ed8436210419a836c81771b7c32689450425003e068897f12f60b3405d841d001d02ee4b786e3083a25bc188895510a9003e05280ed17d625ec3348cf312f2327c19280091b3a03440be897f06220b34684803f0bb234b460a881d1b8e2f4c2ed800f0f6605745c088e5014e1a7c23d8cb7017606bc04387fb172e2a045cf886f140214440e6856e81771b7c05d400f83a6003c12384d881db00fc3cf40df929e0c2a068c03f12ea1e7a05dc565099a20a424a874c807f25e40528325007e07c4068829112f60c0402d80dd14b2133441480bb01be1b340ae82d881bf25bc33282b481a300fc0f880a512fe0c44202897b00a214b4027c97f078e18ea01fc975064a10ac01f897b01a225bc37180df088e097402740df81a225ec4b781291b3a0c0401f832b19e625546e3842b014a0c942ec8d2d0f0630545e98d0902fa35b45f48b11107a1c7c4ba85df0d42327c5c180d310b6191423f8a8110de144435f893912de20445ee82e5195212bc6898d25119224141078d71060a34846878cfd0c1228844c9869d01762e5c2f5893a81a325d401f842b064a2514027406792ea24fc068404f809e18b41ef403f81be3424155832502fa25fc188832b12aa371c21580a5162234b460a8c9f12f60c0402d81f9078e0a6c0f381ad028e04bc1ed83b706c20da41b88629047e226c17d8265007e03b4033849e85372fa441e871f12ea177c350847b19e617644b78b810012034c6ce885b0c8a2a0443785110ade12bc3788bd317b9037e0be897f062210ac4aa83fd014a0bf41958cf31b8e2fa4588883d0e3e25d42ef86a1064a17646968c150682079c64f847b12f60c0402d82f903f208fc6ce8bd30536029c3228d09150232dc35280de868305f42158955065633cc6e38b11107a0c942ec8d2d12de2e04069885b096219145408c9f10de14444bd80091b3a2f4c5ee86f11a12133a195c42b014a19a44bd4325885625f4052866912f50c4e1dd8a7c805b07c4180805b00590c364f682d882fb05f420e8979014a05f4449897b12b219a2183c5110d8105260a48054859b25fc1928470818b2e0c16680d30df2031458840ab8d3a220a054c669015602a2174c7970ac61a2c12b41f9880207e416742e5982a1bc2170c97517d2177c1d642d38a0e0c4a168c241048e048212dc7310aee096a0b8cd6d1b8e260467f8d151a4a2324482820f1ae20c140b88d2080db2604150806c857724644e187348393118c0e440e5851e039203cc50b00f10a063708280856b1c3c36c4281899a20a424a427f80161a7c5e9835284eb014c4d0426f811a1672127c3850bc5077e4f1840f138608bc0ef424d8746259211dc97911de115417241e38a0604040f1423591f60f52119c89d08ad08be593857f1649044e5f489750c6e29dc2be80b50202044a109c50f0ff9083e20e83f8841b1ae40a240e5947615b407241cb89820c320e4c57f0a6d06be60086c317fd063e010801f0c39062e07a80f71159061e0818105115901de4be844300ed05f64aa898082eb28dc60a86f082e33424687413b993e18242d9845681a302bc24480d082272464389410f89ae12f41be40f989e20bba04fc85b013e2012071c13b021e181205fc8c91b8e218a05cc2490bed02a61c380a90cd102b609d839880ef13143d88632809f327c05c8503162220f438f807701c625e40c38b8301a6216c34f896f07a2141c284850b04e2014c019805d12f632dc0b881290c8a367423f804f001a201465480ad0e2e32fc45383df051635b41e38235060219342738d2d0bb20f7c49f8291015e1d9c2e3886b115a173c08d8a77011a21cc06c86c103de24e407c831107ee0a843c182b3017d03e66798cfd1a2a3494464890507f235c41828d211a12343a027c0b90a062c4441e871f00ee038c4bc81871706034c42d869f193e01744bd81710c8a11fc4b781291b3a0c0465b805306221934284850b1a5a25541e88271006628a46848cf304ea17641ef893f015e1d9c6b685c7115a173c355808d0a2230545e980d90d7e2a045ee8381127232a42578cbf009d038e05c807700ba25d44bc817112f502e603b805312aa02e432d864d0caa195c4ba89791052058c0898259105210142668311145227c455583a9087a13bc22240b980661b841bc407781c625f4150897912aa02e401989750c9a24fc3b380af00a60c4427c835106ae0d6c4be82710a16140c1fb82a1091e))) (q (ReplayFast.packedGroup 6 0x25f407e8829099a25d4401864d0dc209c43698507013a25fc49f829107be02ec2e381ab0d0a173c33c897b011a0e041d9830100b6118c16441ef8b121d04300811912e22e5c5c1803f02f2204403e885b112628dc3228d6d05c21bc443784af0a2205dc4bf8d7d04b6342405f417792fa25d44bc84b506220d9c68481770d6a0dd46bf893f13f60f7a04ec97912e6224c4be8829099a200c4bb864d12a2253c4ac86e1083a0c441be82ad0706118c09e8141135214bc0f082150e4e15ec0a183b5069e097447084470bce25ec468805714560c444bc8829083a09a447085e712f609244688301078e07e416a849d0cbe037404e837703de21e4107437d862225e44be882912e613344bb864d12a2253c4aa86e1083a123c35383fb0bca1a041b386b70d620c2c23189a906fa26321a7c97d07620d3a1c1c97d099a20a419b83670f0a13fc2228177080e10f21b3c97d088620a4266874d04ae0d9c3a441ab92fe25c447d81aa870325f441484cd087228bc51841b383661cec12b417392f2239c39788430c8e147c0b9437d91c21db211ac23512fd0dd664f897912fa33cc44985d9095e35b405f40b7944216d405b437192fa0c4420283a90bfd06566798cb7193e25e465484af032906865d481a117550a9e4ba84dd0d6a0a9a032c97d105201921b7c3fb0d910db649f85c90df21f2a1b5c97d088620a4266874d04ae0ab43bc8a3080df25f432a806f13e90d9e1fd8a3086bf13841ef435d9a1202fa1abc97912de119c33288ef05ca094a0fac405062201ec21e80fd0dc220a426683a903ea1c9c4fa86810d920f4c52b836b08c61254138870f03c20974180874b0c9d0d4614880fd0dc220a4266849503c616c40a9434f8a4e18521a4cafb0536005451b8b27164a24642bc8544856f0fdc15b86e8868b0a2c387432f914a0cba109c97912de119c3ff8212868325d426386b50d050cd60a0825686671ffc2c740e5811603942cc432b92ea193406e8067039310640e48256864b1a4c39f428385061f6c279415d952a0572182cd0902650bfe557805483bb327c4bc84af03ba02fa091c9791052213c428825313ee048a17ec24510e90bd6434889e85db25d4129891d0b861a3a174c97908ce1dba03cc96f0dca01e20bdcd6d026624e46be8cfd02f500c66b6893919fa00c454b42e592f21d8424242d3827602fa0caccbf1afa25fc65b897b1ada02fc0ca8d8d1b1e29dc1c782d2801f25e4245896f001e17a420e82a10a3203040db87e685c7029c07642a3964e2c942c7858105450b664aa897685a722dc1a3417b9a1e00c42d5817a846735f46b68233026602fc49c8030859b0c04301851c843f32ac30484af043d0b162808162806335f44bf8d1b058e17643ea8030808b1c6c4bf872b08760112160cb9512e22bec4b78b830146098215fcb27164a24642bc8712832b35b44be8cf30a6233f40998d0f1272057446481cd144a23043838d1b1a3a0b1c0688813032a0eba15ac8a7111109864c9886d15f6264c3e985cb0cd6040c2c7422f938608bc13040db81b6096c41285328547160c012429b8b5a228a13ac85d117909964b786ed001d05ee4648a250d82230449c8d710e0e360c6cb817a847f1ed451088c90c120bb40e641db83b608e211dcd9d090d077668d82c703b905be4c9816f0c5507ae06281ea836335fc383897f01a206c41d7421f8f6a33f44648d0f118207320d8c4b50361084e477876a839b35b40e64051814a01420bfc3c702fd0846347876706ea28fa004c9590011083e1a582110689076e3e7880a806335b4687815d119200c45128d710e0e23040688d1d075e20240cac0911076076a0c8c195000606420bdc0d102f507ae04883ae83cf343c0c5896081a7034c3e7831283bb12bc6548133197e24e437780d1075e02442438d95144a23243da812f1a3a343c40487a8839b35c401840bf8d7e1ed449c80be82f705ec1d741b183b602420bdc487012100c66b6817b105a121c04883af006206b6383817d096a35f20cbcd7102f5064668d8d1d052a0b14160819082fb2414381417b920a361a0aecd151a4d04ce68986c4825f344c69341258e3e1a82076c71f0d3d002e005869e81a3371c34a40c59b8e1a5a048cdc701210306419842b102a0b5a05dc4e710d502ae32a83a081531fcc1514089820a1682040c65705a501f6055897680f70f744c0405981a610b201fc0c512ed00de15f8980806b02244ba4009801225544c0400f866625ba004c41d01a200244b7897b001e057418085cc801f0344004896f12f6057414f89e70fbe21dc060807a801325e44bd80d10012003c3718aab06021732007c8ef064a003c01b803f0cea0e5c30989f704e900264778325001e0a444bd80091b3a342401b89551b8e034401f85d91a5a05f46b682490482091c64f8715015233cc01a8329063e1c6448688dd0e6e111c5cb8cb700fa27c402c8c1501762fac13f847b0aca1c4c355812f0a2213844c386bf026a24e40928a0115022f4c1a987fb17fe06c4165405992f6279c1238035063e111c00783250492090439b82f511de00fc076867511de0a4436f86130a1e117c0ee823a806b25ec192800f01a2091c12486df006e00fc01a829f15561f7c3bc812f0caa166c040807a806b0c9436f824900b2003c4778291006a03b412b86ac825f) (q (ReplayFast.packedGroup 6 0xc741948d0912b234b44a8894f1b3a25cc3708c9f12f22bec2d6803102e603fc016803112ee25541508237083a27c41ff8403081a28a418f831d06520fdc4ac8951129e36744b986e112f2078c003802d12ee255420e8a29063e0c743018973005a25dc4aa80ff054225e4018841d14520c7c4ac86e101c9001e4b8804b000e0ca4198867b0ace095a003cd6d0c06327c5ca827f15f60a6c13a847f12e21bfc4bf88fb12f214044568d7d1a1234b40b48783036a0b9c16f802704ae245c022874304c6287c1148cf5008619840128467000e2e0c4c580a3196e1aac28880bf0d1a28040d0813682e72c441808603059a16ec247899101820b5c1688cf517a616644b88b950536029c1718bdd0a960a3c15888fb009627bc511847f023228ec68d8beb1ada2e0c160825b17e610dc149875681cb0c040f8805b01ca2642018c97712aa0a8411b8d7d12fe10744f8840314520c7c18e83291a1225646968d9d12e6327c4bc8afb0b5a09c4281850706721e0c60a8b11033a0b443ef82e705be16ec4b88b950536166467a8bd313de23ec0258a2310b60ac45ee854b09be35b45f5896f17060b0468d8a8117e6028c437854f0a2232a425786bf006202fc12785a4805b25dc4b986e1083a25e44be84cd105203f40b9897f052227d4016885709ce0ca438784b902320d9a016c17312ee34244b981d912fa25e407f8977083a05cc4bf829112e600ec26689590dc21c3c12e802d02ee25ea016c1dd12ee140c36986d504e203fc20e897312fa00ec4bc80fd105213344ac86e1013a25fc49f83df0b8e25ec025830112e21b340f8805b005a284c06e822d03c2118c3e541dd97d625dc2818b11182a25f44bc8955083a05cc4bf82910e1e141c6be85d912e6224c684803b19e625646968951129e367464f8afb0b5a25c45ca829b11f602ac2e2827510fe2e0c0ac8a8101460a8c43783490a222fcc35f854f195212bc1ba80311b1a07e42d241d992f625e44a7895112fe083c5888afb0b5a25f43a08b830472216c07688290c02096c6be803b19e6256469689551b3a107464f822b12f2253c4a8897f041e2c4457d85ad12fa1d045c1823910b603b4414860104b61b8407e829113ea35f401d8cf312b234b44aa8d9d083a327c40881d912fa00ec4088afb0b5a25e43a08b830472216c0768951129e25fc414860104b635f44498d6d0bb203f467989591a5a25546ce841d193e012c5cb8cb7014628dc2e8847f046a1bec60a8b11150221bc500851103ba02fc2ac82bf0d1908d64bf897d12f20a444fa86e106f107660ec847f182a0de4540886f0a220dd40b580a308462e5c2c782a30c1623ec3a184f6845725c45ca804b014609d45f5834908fe2fcc60a8a810a9e085e437851106e9083e4be84cd10521b8408c84430c02129c131856914621d0c39680250a4e1e7432041f9871a22d42aa41778a060c04138897d10520a1c36681f100b60cf450980dd0552111c0f08aaf049905ce07f897712aa10744bc897d12e607d44bd40ff92ee25544b986e1083a25e4107897312ea177c57d85ad17d204944bb89591a5a25546ce86e1083a327c4bc8c15100611ec0bb8a2907ee0a841948311063a0c7c1f5897f1afa180c206848f01fe25e40bb82a1083a25cc4ba880312ee2554514831f063a180c4bd816903f225cc20e897712aa05dc514831112ea193415083f707d6103419486d3035620443b3850912f2200c18f831d0c06123c58885df15f616b45f48125193e305423d89591a5a25444a78d9d004e095c3ff8235170600fc5cb885b00fa191451b8a810de221bc6548871114e07bc67a84af02e6146c28f8b271086342405a88e70c1205ea0b9c9750c9a0a841fb83eb081a1d9c514831112fe134c4bc831f063a180c2478d7d1a5a1b840b9821712ea25e4432830b0271085e6b68d09017d05ce514831f063a180c15083f707d610343b3831112fe134c4bc848f1afa34b410b817312e9085e6b68d09017d03fe19d858903f625c45cb88110066076c4bd862d10b60c040b4805b0c8a0cac54080ff02061ffc3a181ef1a1221bc01384d3170633d403e8511146e1bc425780bf1ada29c418d83550595083e4b7846711de00ec4be8a29063a0c7c4bd820f054210744bb895507ee0fac2068979145225ec18e897312ea193413886d30a06141c0b48767033a210c0fc8256841f180c180800e807725e44b784670dc220a407e803b06ad07e64bc846312ee25cc4ba864d054210744aa83f707d61034514831106521b4c0d58509063e0c74301848f12fe25444a7895906020ce44c8805b0f06091c0fc83f707d610344ba83df0ee20ada0fcc141051e181c046887b08ee171c358830b0e1e19842f382bd0e8a085c47085910fd105064bc84630dc205044d4852f0bce15fc470826f01c107be4bf874312f20a441ef87bd0b8e230c115864282ef25cc4ba85df15f616b45f48125193e305423d897712b234b44aa8d9d0dc210744bc897d19e6133441480fd03de05dc4bc897712e625f407e82710da6141c273809d12fd05de2c487410c0204644b88b97170600fc408807d10b6156c51b864509ce0b84378897f10de14440bb41ef92f225dc4b9897d01fa20a42668cf312ea177c57d85ad17d2049464f8c1508f625646968951129e25546ce86e1083a07bc4bc897712e6) (ReplayFast.packedGroup 6 0x25542478067048e0904061880d17a632a4257899314421824684817a800303fc0138977008e25cc4b8801319ea2bec2d68b9703b6216c0768c9f182a11ec0038165100a21bc28889751006016c42c8d2d0dc2367432d837903f625540008247048201244068071195212bc3548267196e332c65f8a771a1205ea000c04712ee253c07f801312fe25e44b9897100a618b4013895512ea1b84003865b06f21bf40fd8d6d1afa33d457d85ad172e076c42d80ed193e305423d8165100a21bc288880316222fa4180881112fa0a8442c8d2d1b3a0b6c28e82e700c202c404580011a1202145c1800d195212bc0bd85a501ee02d2045c36512e2016c69684d9155e203403884af0d52060c1dc83cb031206441c5835c810b25cc370897908ce072c4a34027802625fc4b9897512f225dc180897d01fe0a8437080070cb6239c01382710672192c1a2848f06fe1ca423088f90c8e147c06f8138804f004c4bf897312ea200c4bb89710602016c07f86e112fa001c32d837903f6253c013837f009201c416540278dfa07ec4b9897f0516211c4bc80530c5a24fc15086e1000e196c505853501161d140a88253079a130424c8420802733d457d85ad12e22e5c0ed885b01da327c60a847b000e03fc0b2880510de14444b9804712ea200c58885df17d225e44bb830112fa0a8442c8d2d1b3a196c0098d6d0cba0fdc25a820b0622009c19d82710672192c2478247101a2f4c0808ca9095e05bc1828a211272182467e815d119205f44d681cd01ca34246ca8d0f144a23046bf80af0031009e105897100b60a840fd802700e6033a009c971078e25cc4ba880312f225dc180805b12fa03fc1508859000e196c4738955002607ec19d83390ea60214138864b049202bc06c828506b613e2042c97115f616b45cb81db000e03fc42d8165100a327c67a897912ee011c4b9897d12ea2164401801303f60cec19c8241048e20342578ca90ea62f4c4aa80ed182a11ec43785110bbe2fa41808811054234b43708d9d0cb61b5c325848f0202264c510860919fa027404285950d660ed409c851f08c104064b988031622001c32d8afb00fa103c0618b83164e146c2ee401392e20f1c02d86a900e2012400982cc81ff25dc4aa8980804f25c402d81fb089219740934019858e25e43ad80270032118c0af849f02c217b41a540f7964e08bc12d80be81872bec051840f06662e0a042cc9f115a168a023c0470836011c4be80c312ee11444bc896f08ce25cc370807909de23bc46d82a1048a021402140c392ee011c4be841b08a2030c0948970818725cc4bb86e1000e196c1bc841b110a1be4061897481eb0a944c74047808e25da072c48707ae07aa06cc28312f1022e045897e813b057418288c9086235fc19284270361022e29e810c800f001c4c0895512ed011e4aa8980807b2bec0ef816c806325e4376846705d21ab41a08334800f25dc4ac800712e625dc4bc8031007a011c2de86e1083a255446c88d3145225f4266882901fa022c4bf8a510b7e0a440ac89f503fa0fb2045ca29011625f2023c97712e600c40038979007a16f4370841d12aa28a44be84cd105203f4045897912ee25cc20e803d12aa28a44be80fd0062001c6848cf31b3a1f4c0438d2d01ee040448b81af020a327c57d897f1afa011c270829106a20d7c5ca829b0e1e2c445f5827f04ea1d0423f8b8301460d2409b8bf310de14441ba8c1513c5022e20283a907d210f413686c703d100f6003803101ee040448b897712e60ca418b8311063a0c7c684897b12fe23ec2df8159115625444a788b1007a08042de84e112aa35f46ce87d312f2021c69681af020a107464f8afb0b5a012c5f58125011625fc47d8053013a187c4be86ff05420b4426c408b972a0a6c0eb861b04ea01742ae81fb0dfe11fc00a840f182a0c0c0b583010c0621bc65480d910e2229c045899106e900c6003897312ee25e44b8803101ca011e082841d09de25542708a2912fa03f41af829112ea27d414f8047055202744bd40e592e200c44bf897b12e625dc003810501ee1b8420e897909de25544a78951028e28a44be84cd105203f40fa89750c9a1acc2ad8047055a0aac1548447155e1f7c401830100aa0e8c175852f0da628cc3478687039e16e4203859f04a6023449082e5151211aa023c36f074900c64bd841d12ee0c5c4b9800712e20c4418e831f01ca25fc270897909de0414370809d12fa0a84018804681cb25fc4ba864d12f60c0402d860300cd027637084cd05220d44387812105a201be1758148808f0b3430180e505a1010e42181b2800f25dc4aa897b008625e44bb8973000e08844be80fd1052133418b86e1083a09140fa806f083a25dc0038317044225f4023897912e6010c0fa897f048a20a426686e10da60cf415682ab055201144be8979105212ac10a8063073e00ea037c741023225bc0378367013a0ab415582a909561f941cf409d8ef200b2022c4630f0214bc0a184408087001c1108045008625ea022c977000e08844be8317083a25c4023897a808725d44bb86f912e619343708379083a25dc003831712fa011c12286f912e619344bc8829099a1b8419e82ad066e010c4bb82710df20272021c97f0b920db44a989a6805b03d40818a40800f25ec016897712aa03fc15082371afa25fc20e8a29063e)))) (q (q (ReplayFast.packedGroup 6 0x20341308ca9095e28843608609127233f437785ab120e0392018cc15193e2fa457d85ad12e625d42ef812508f60044003897912ee00545e980a70c8a2a044378001002635b40118245009612d41888d9d0492256469688030dc2196c37c86d70b7a0c0458889550bb2133441483f7054201ec209878310c2342420082b300620d2c1d58b83001a0c9c2e58ca9144221c445382d2802b25dc011897312ea200c37080070cb61be436b858912b20c040088339142600544bc8001105225cc266833712ee1b84003865b12ea1be436b85bd060223ec4cf85c906da12cc046846303c2038200ac97f12f225dc00889730dc2008c4ba8589067a0aac154800707c201046ce84b50b7a000441484cd0672200c180865b0df21b5c4ac8a13066e163c6848cf31a5a305464f8be915f616b42ef812508f62c444aa8d7f002a034c019809f1092085a019c01112f225dc4b986e1004625d42c4833d088e16f40008829099a0ce44018301000e196c37c86d712b2284c19b858f19e60f6c1f082a90556305464f8be915f616b42ef812508f62c442ad895501fa04a455780d3078e14a40268d9d00aa027c1a183a310de097c2888257073a00cc09e87dd001a1c9c08e401599e6327c5f48afb0b5a25cc4ba85df024a11ec14d8015013e1bc410b4041877a0e7a011c97912ee25cc4ba8803060200042ad894f01fa133441480070cb625c402d804104e2008c124804712ee01042858d2d0002004400389790046090412380131ada176457d85ad12e625d42ef8971172e076c04f880d193e32a44388c1517d2049423d886f114e0924414810110222f4c4c98a2102761b0449c860902523674401805b1622156c4aa80fd0cb605c4021829106be0f7c4a3825d0b8e2e0c024832d03f61754106868e808f25fc49f83df09ce09742e3804903f61a3c4a881ef02821e12021c4b51a5a35fc68480be804725dc020850b1a5a305464f8be915f616b44b989750bbe049423d8007002225c45cb81db013e21bc4bc81291b3a00042ad89550bb203f419c8cf311263424288804312ee01042858d2d12f225cc19c88931ada00042ec8c15193e2fa457d85ad12ea177c092847b000e00444b88b9703b6027c4378cf30a2209c468486bf12720cf415482ab155e0f6c1f081291b3a200c02d88111622156c4aa80fd096a0f1c0bf802305220d7c4a385d51706003405a821e8047001c57d85ad12e6004404f8d7f06ea20340ba8023081e24641a1404392fe0a444a3800d032901064b98975100625c402d89770002156c4bc80fd0dc2001c32d837903f60104024825d00e6058c224897e808325e40038973000225dc07e801112ea1b8432d837910b234b457d85ad0bbe25c45cb81db013e1d040068c9f195221c460a8be9024a11ec43788a70dfa07ec5c184cd105204640948d9d1022200c5888955129e010400689710252367402d8301078e1aa4038803306b226d2020c97f07be14ec1458cb7197e044c68482328067006425a8d2d1afe34241ba401981ea0b32009c97912e603f437084cd1052001c32d8733027a249c08f4011952625da007c4670dda23bc044400180020f5c4bb400192fa001c4bb800f00f2004c15082d9000206940d186350fbe00441664001800e25f44bb800f00260004150897312f225bc23386e10cb625d437c851502d2123c109871908120d02009c97712aa2602007c97d000e003c00981a5034621644c880b10542221431a4013801e25dc023800112e61b846ce8cf512fa001c32d8c9f12f22bec2d6897517d2177c37c8959024a34b436b8301054230544d6842f0b12147428c816908f6253c4a88b110a0e1424123824117a6029c3228a8110de14442de80131ada0fdc02583110032342435f8939006625cc2de8afb0b5a2f4c05386451502327c4088027195212bc1fb8d6d12e616f45f48afb0b5a25d42ef8125193e11ec0538645150221bc2888959054234b46ce80070cb625e425a831110c2006468486bf12721ed405f88c91afe073447d859309ce230435c8a231a1e05145c18cfd0576219c2d24033972a0a6c080880d04c232a4257823e804f001c57d800d101a1ffc2c78312802725e4473890f0e521184323851f0895003e4bb8955130100064be800710b203fc1508001034a068c3ef81a70c6a00441664001800225e44b9897712de0994477846709de19944be80ff05421b84003865b12ea0c0400782710a0e192c2478041036e1ffc11e8257098e253c4a886d30a5e1d9c2ba857709a1003e4b98979008e25dc00085971ada21646968cf5193e2bec2d68971172e076c42d80ed02ca11fc00380ff100a21bc288897d170225bc051897500262c4402c8c150de212bc182893919520c044aa85df17d2099423384ef05421b846ce865b06f207ec01982090dfa253c007862d00c2009c4bf8d7d01b61bbc0728d95144a23240ae8cfd0b4a288402187df00e201cc5e981810b96064c2ea404392f223bc23389730dc2282c04287610085009e105860300e61f1a009c9731005000607f885912ee25f40038001034a068c4c880b112aa0352000c97912ee011c4b989710602016c57d85ad172e076c42d80ed193e305423d881112fa03fc15088591a5a367467a80070cb625d45f481650bbe200c4028b1110de1444009897f004e000413883390c96) (q (ReplayFast.packedGroup 6 0xfc4bb864d0df230542ef8119009e278c3e9877b07060ea45f440fd903212bc3da88c9007a02dc4b08187076a13843e540c792f2029c47d8847018d012e4bb804b12f5031e13c82ee814f25ec47d81190f62029c08e837f0232000418689730173131407e40a7823e138c08c87b1127e031c4bd85c911f600044bc8121014a25dc37c866301d61f0430d86af03fe110c2e9894f0cd21fa427489c5129a029c35e84bf091a10d405c892a824325644bb411f801225ca08ec95912ed04360868974813700245ca827e806312d4018402d92ee0a044bc4027804e00b42ec809a823300044be85d3023225ec08e895912ed0476052866882331f644bb4113868e1d6c339410d8df20bb2075c0eb12e104161b982b880cb25e41b58064816300040588978809301244be410192f206fc00040ff92f220a442540fd92f2081400040f7903617e2033c06712f103d6418897881e712ac4bc40ed8a4a25e2003c0070a2e2602032c97900ca260203bc07712f101e620580788147028c4bc403b83ee00ea074c2dd0001016e02d897880c301844bc405980120162007c00f12f103960d4897881bf15044bc40dd912625e2043c08712f1036e12189788123152c26f81ec80eb02940004031944a00be377802f0062024403a40d9855a0f12005cbd312e600245ca800a81af2f4c4b98009172a0d4a048c0b9012100ce05c8032805f02e4017403d817200f206ac955130101b605c806c80f702e403d4037817200da069c0b903a5034605c8236819f02e444a40c5817227c2061c0b9145102fe05c8a62817702e41f44035853200d430e40ab89b602aa05cc95512ed02de68485d911d102d6125844681631db405c8604815f27dc3b485fc81571fcc41a844e815325c431280e30881029e2af818c8013000400489768067289401940a392de11941bd409d918e16a2045c95912ed01c64bc8977001201c2044c8ef00b5021665b85308047222c011403b882a0efc0c240338066200401d407983ee0b3a01dc03b012201d62e983ae80e726ec4b8407192e209e40df40498fa6012202ccbeb12ea2e544b78b8100b21a74250406f99e612bc40c8cf312fa1ed409781e702f1016e4b784650c4a1e5402d896e80cf25ec4ba818b030e0d1c456878504210186423832e80b7119409640498fea0e4429f404792c2011c0244059912e2e544b8896f170217c434e88cc80ab17642d5400b86a6002a029c85d0015013e31087b6809b278c21f4029805225c2024c46d01e500662ec8018807325f42228443007100f66b68197035a00bc1d78091006200f425a8d7d1001011e0c781870f5901162218631015100ee6c8803a80872f4c2a54041912e20f406b403d9b2e08ea01dcd97086500ce6ca80c48063365411d402f9b3a0342016c34d0265009e1a686be804709f435f401984fa1b0200ac64d06d9004e48e80ba80230e2400040078f56284a000c97b000225cc003803b12ed001e008841d002225e4000897312ee03f437084cd1052001c32d8c9f15f616b460a8015034a068c5e980130fbe029c171847b003225fc4aa8291005a216421780271a5a2c445f58301006233cc01182710a0e0cf43878a1309ce111c05584e1066e342402b8b83001a05dc2c78521047232a45ca82c103c2152c402887105ea02dc1d1886f056a1824017817b029e3672011c01112f225dc00a8007034606943ef800112e600644bf89550cb600b442c842f00620c0437084cd10520de401181fb0e2a13643018057055a037419b8042806301b418e82cc805b25e4000801912fe0a444bb897312aa00440038015034a068c3ef86e1099a25c401687df067201bc06a402d805a142c38784e102ed00b600381a512e61b84266897905d6008c17f8714804725cc266897910521b8408c80070cb60c7415487790d9200b41b540198022001c00a81a512f225dc0d187df000225cc07e86e1099a20a432d8311004621642178301003200c438a84d90c06010402b82ad0a420cdc019829111f6010c28386d30e1e139c270817703c2011410e40338022001c00a81a3034a25e44bb87df12e6008c32d842f10b200041888019006234240208d9d09b20f8c3018715004e2fac6798b111a5a12d460a8c9f15f616b45e982e308f627546bf8033172a0a6c13a880517ba21bc5f9851106ea154c2da803c808725e44b980fd0dc220a4003865b06f2072424484e10102058a019c1f10ca62abc026804e80630aa4113877901d1009e32d842f060206940d187df0dc21be42c486d7067a071c0ab402380ea00564bc8977000225cc4a7801101fa1b842668829000e196c4ba88030ab60c0401185bd0df2256436b8951002a092412282470096004c013829111f60f7c27380bb0b920bb425988dd04ba19e4185814102c2111c1d984430f061cb43a18a6d14620acc3844027982a327c5f48afb0b5a25cc4ba85df024a11ec008800712f225dc00a8241048e2f4c0538645150221bc00080131ada008c122804b096a367412489591a5a1b842c48803162225542ec88291afe00c467985110066305464f8be915f616b44b989750bbe049423d801112f225dc00a8241048e2f4c0538645150221bc6bf803119e6144400080131ada008c122804b1b3a092440189590b7a2c444aa85d9105220440218027095d00ce5ca829b0202) (ReplayFast.packedGroup 6 0x6c1fb897d12e60fd41f983fb062e009c4b8841b12ee00041228979011600141d380a505f20c04125802305f6036415582a9029a0f6412e811701ca0e7c0cf82fd06320f341df87d1131625fc09a81e505220084017805d0c3218bc41b8166805f14842f580e0804325c437f807302a5006e01783170116006c0108023800202d417c4021874e0f9408b8096803f068c523401b805e0c5c013897112ee022c0008245000a25bc01e803505f20c0406c82ab0552010c01e8035004e25c44bb810900361be447d82c280370424013896f007a00d44b8801b11f60c5200dc02f1ada022c6968d090036008414a80e919e630540138b9512de2e0447284ed00a6327c23d8275150221bc13d8939007a00d40c7801f021203a4679808b193e25bc01e8979004e2e0447284ed12e217c46848b951a5a00140108c150226008c4b889770dfe110441b856480472c4434e816b196e206200fc01f11921ed43468cb71401007e0178d6d0036007c3eb817d0212000404582f905520c0401e8035062e009c4b88977006623ec6be8219080a0dcc4e380bb026a06e40de8715011e1bfc011404392ea1be4021897712e225d437c88fb0585010e4bf83bd04320dcc1878363026a0f0c41b87f909ba07cc0e88069020900f6074897c806b01741228301012600f4031402f805e0364150803501be25ca01ac001083625ec1228979005e0aac1548027054225f43998301014a03dc021808b061a03640028035008900c60ad8030808b095c000841b12f20c0412280a501ee1ccc4bb88e701c60114111825d020225ca022c9790e660a744b8896f033220dc23280a90dce1b6c25487010f420bdc3d286a30fee15ca021c97b060225e4122897712fe0ef410c88e701260a240e8805d052e0264307836311aa04c201ac02f054200d44be403d810602540cd403580c225ca018c13f016100be4bd800101160be2014c6cb0a55009e00489728047015c47f401d8bb20c1a009c01312e500566b6803080271f64000801d19e60054009897b0fb2022c1808001014a00344bf80e70622008c202852d0a4203c40e181f706d20c8c186827304ee0d82011cd090fb2004c0008c15001a25fc5888009112e2e5442e8043150212d400e8d7f17d20b1c64f8c15013611ec437827b011634b422e80dd1ada24e40178a2511921ed425789e317a61dea00ec08b014a25ec20e8668802b30543ec80130002327c0068d7f12fe2c440048897172a25d45f58275150200746848c15013611ec43782c719e609ec0458d2d0012225c22e8bd30ef6278c25787b511921a6400a8d6d01b90076045803f12f5005625a802f17a628943bd804c80271f6400989731005004e4ba800d12fe25cc2028013062202ec00489710efd004e0068beb12b230542e9897301ae002c22e87fb1502109465b83f719e60fcc1fa897f096a305422e8beb0ff62a044bd80091a5a35fc68482c7003a004c1fb80dc802735b4009897112ea101403c877f193e00d411240138f6a2324512802f0d321a94183400d801a25c40048972801b0034423897712f6005447d8119000225cc4bc808b09aa27bc17782490f6202e4186400d92e6174c00a897712b200044bd80a50cd230544bc811900260a441808c9f1a5a253c4a8802711f6003402480c9019a215c2e2845909c219543dc8b8300461bfc01485610a9a011424085570a8e1544227837901b219c433f867d018213d42754023996e20646798b9504fe11ec08c85d91a1235b44bd8beb1622225c34e827515021a94500806f00462324208803d016e044c02386dd17a6264a024ccb712ee25644bd80010ba6327c0068819002a02943348cf30026009c5ca827f182a11ec4bc8119052217646848d2d129e25446b680490f62195c26283971622225c13a8a810d4a280404280230f6a24e4464803d016e25846658ccd0f4e1e8c37088290e1e0de437a834e809325dc08c86e1099a012a006c97712f204640248b11072e0b144bb8119002a004c4ba85d300922c441cb86ff12f20a444a78951004e23ec06488570b8a1164270865508de00a42b087b9001a155c2a38551008a113c1bc80d90ce203143cd84cb080a1caa024c9770026009c5ca8c15112e0164024845917061a740b585b50aa5012608c897712b225ec00085d312f2004c0138897002a305441484cd0dc20294334829106022e54387804b0f62195c040810f072e01241bc808d02d607ec457869d01de03fc5c1404b92ee25ec00089790232004c4ba82910e1e20a418080a502c60b14316845b046100fe150807f03460342013c00912e5005606a89768027004c29c8976802725cc4bd808b0002174c0258977002609c43348cf3009e031c6b68d2d182a327c04d847b0df200243e08979014e32dc08c8d090522058c4a384e11706003401f801511ca206404f81870d4a2804037802712c2232420880b70079004e027804b12ee0024075805d0df2196c4bc80a712f6046400085890522058c0098671021a03ec0dd81c11055013e4bb86f90192032c1da404b8ba625cc063800912ee03ac32686f912f2029c08c82910096251c0858738809735b44b9808b1a5a012c1888d0917a6035c60a803f012204642ec80c319e609ec49c854b150225e4148893f12ee002437c87c10c9a327c65b85c901fa00245ca8b8300fa))) (q (q (ReplayFast.packedGroup 5 0x5340a780d30436081a010c97d048a0004045805f0619007e00f8025054225f404582450002017c186401f8052008c00f897112ee25cc0438317004a0a844be80d90042006c0768a09072600e2014c02312de25cc4bc801f12e223bc02d40258002022c17c40238116000400d814d05f10086045801b00d6008c017801f12e225bc00d811b12e625e44bb86df0f7e188c3138475010e00a4003803712fa0c5c0358245000a106c00080d90552111c39b802b004a0fec5048925124200ec18080f701e6085401e8103004225c201ec02707260bca01dc97d0886095c3a687430e5a03dc2eb85710c820c240a5402f81160be4000402592fa110c4bc80e501da095c5138827104203dc2eb87430612190445f893d004900a6003803712fa0c5c00d841b12ee0cfc49380bf01b2053406f896f010e028c06d80f500ee1c72013c3010141008637f8020803f00244b9401b803600244b9401b8836007c4bf832112e625ec17e816112ee25c41228979003625f40038001074e016c043802712e625c44bb841b003e25fc190897b05fa0e9c043816100b625bc4bc801b12fa001c2b28064804f009c052830101ee0dc200fc317003d00864b78029015620e4088401f92f60084122801b12fa106c4bb872512e625e44bb895912e2000417c801f04ba1164011896e803f25dc1cb829112e21bfc0038153015e120c4b78971062e23ec0a682a9055600040478135003e088a010c245003625f40038005083625dc0008051004e0294180803b12b20bec17c830d05e21c940cf80cf12e2262c3e8802112e5009e1808001014a091400381a301160be4059830c804303c4017825500ae0454223401b806e001e0038971001225ca003c97312ea006c000808b083625ec12285cd00ea00844bc80f7000e24fc4bf803305520aac06c89770b7a0c841de80270df20e7c02d80f30e5a1c9c3b983b480370c044bd400792f60c044bd801b12ee106c010802712e60c841de80070116091400085cd05560aa41cf4007848a25e44b788ef060225d432686f912de1ce413885bd12f2001c07b803c803725cc04589770b7a25e4013802112f6091420d80010602173405280d901ee010c4bb841b12f609140108973011600044bf8975003625e43268301014a03dc10185c9054e16f437c802304ba03ac0d5816313ee041c04e404392de23bc01ec9750c9a016c1538394806b25d42de807080670c8420d816111de0bf40a6896e804f03a44bd402192f603a44be401b801225ca002c97b00360fdc4be802712ee00041228979000a25cc4b8808712de0fec045841b014a0be418080d901ee03b4477805a800b) (ReplayFast.packedGroup 4 0x19344b94011800a006c4bb8979001a25fc003840512ea1be408c88e7000223444bc87330986004429183788037174c00d8977000a25e4006897f000e10144ba86f9081a046439988e712f6022c00080a5060202f400f8973124e19343aa82a704f201dc12b80f913ee09ac083810b0c721d7c2c489510c91007e4bc80ad01c6092407b401b8232006c09185d3000a04644bb8979001a25fc003840512ea103433186f909c6075439988e712f6022c00080a5060202f44b98009124e185c01880768037006c002897911ce23744bd800112ee0014045800d12fe001c2028249061a00d44b9401b8ba603644bd808b00021e3400281190f6209241464007800a00344bf80070ba601ea003c97301b900164bd8001000a036404582f8800b25cc003801f12fe1014190801b000a106c4bb8001001225e44b88021017e02ec15082ab05520534019865b034625f4128873712de021c02d825900561b7c0118007003e25fc190841b004202fc150897d048a0004045805f0619008e07680f31412249449087270e9a04ac01381530b361efc24d83ed0c46189c3be81c512a212dc41a880e8043001c01b802307f600244b88979004203b4012808b003600040a682f8804b02244b74023801225c400f897f077a001c2028321048a006c20d8977010e)) (q (ReplayFast.packedGroup 3 0x1542de806712c1000e65b800512ee00344bf80071ada35fc64f897b011634b40098119182a04ac4b98bd301ae002c30e847b0d56000c2ec800f150228040088005001a25ec4bf808b007e0002008ccf30d1a007449c8015119234243da400f80122e5408c854b00822c44401802d02a9000e003800512ee25e4006897f12e600245ca8971196e305464f800b08f6004c4bd812b0c3a1aac06b8bd3062235b46bf808b1a5a04640008003002e014468485d90ba601b4679827b1272005446487b50d1a2804540854b101623945c18829001e1dfc1b84007800e25c40048972800f00144bb800d12fe001c20289750022) (ReplayFast.packedGroup 2 0x9770fb2000c4ba800112e6200a000c977000a022c000897b0602174c05e8cf31622000c4ba8cb7001a25fc00383111ada35fc64f8d2d023230544b98bd301ae0024326864512e2225c54086f901220abc5008819095e006449c80151192))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080000804000000004002000000000000020084010000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080000804000000004002000000000000020084010000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080000804000000004002000000000000020084010000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 76, 86, 91, 101, 157, 170, 206, 215, 235, 251] 0x800080000804000000004002000000000000020084010000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
