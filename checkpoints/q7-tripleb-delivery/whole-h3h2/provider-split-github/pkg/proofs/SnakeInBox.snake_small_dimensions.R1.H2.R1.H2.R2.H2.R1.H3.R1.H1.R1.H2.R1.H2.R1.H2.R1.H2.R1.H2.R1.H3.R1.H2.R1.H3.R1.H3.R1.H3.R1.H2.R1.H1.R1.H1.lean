import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15deb4566)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xe615c29813) (leaf 0x12222408809))) (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc31833) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1131c7)) (.fork (leaf 0x101163) (leaf 0x11f80e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1d239464869)) (.fork (leaf 0x340580a012223846010) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x185703604)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xf617c2d81b) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021f43683d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde1b43584b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14227c4e899) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16ced229c)) (leaf 0x1ea2d452895)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3446688d)) (.fork (leaf 0xce18c23827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1722844c889) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023045f8b9)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee3a473867)) (.fork (leaf 0x13a2444688b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x12a824))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 49 5 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 60 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x164ec2298)) (leaf 0x1e22c456891)) (.fork (leaf 0xee17c2c857) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21d432855) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b63346588b)) (.fork (leaf 0xda19422825) (leaf 0x121892))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c4778d1)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2bf)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239452865)) (.fork (leaf 0x18622c41803) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1a233c48851)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822844e891) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x152874)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x1b21e42c857) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21a433849) (leaf 0x12589a))) (.fork (.fork (leaf 0x105147) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e2844f897) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e27c4780f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba3544a855)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12c828))) (.fork (.fork (leaf 0x102151) (leaf 0x5702e)) (.fork (leaf 0x1622a452889) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 51 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(start h 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1616bb296)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xea15422815) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61cc29833) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d232462889)) (.fork (leaf 0xda1a432825) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa2744a893) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x18c7112ae)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61bc3582b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1161f7)) (.fork (leaf 0x1822844f891) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x172ede2a0)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xf21642b855) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021e434839) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3344684d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x124818))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842e851) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19a2b44888d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b2354698c5)) (.fork (leaf 0xe21bc3382f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x20238460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 50 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x168eca29a)) (leaf 0x1e62d459893)) (.fork (leaf 0xbe15c29847) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f636c6585b)) (.fork (leaf 0xf21dc33837) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1da3346584d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63d479873)) (.fork (leaf 0x117197) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x10f1bd)) (.fork (leaf 0xc217c2b84f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19226444809) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1101a1) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x154878)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xf617c2e85b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21a432849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd619c31823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16224447889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2402803004003004)) (.fork (leaf 0x1762b45588b) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15eeb656a)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xba1642a815) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61ec39833) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b232463889)) (.fork (leaf 0x1ca19431845) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13a2644a893) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x188f0a2ac)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61b43582b) (leaf 0x12781e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x14227c4e821) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x16fed829e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba3346284d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2844e895) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10aa13) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de39c71867)) (.fork (leaf 0x19a2744688b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e635c69893)) (.fork (leaf 0x10c16d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 49 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(inc h 54 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x165ec4298)) (leaf 0x1762d459893)) (.fork (leaf 0x1ae1642b847) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be36c6985b)) (.fork (leaf 0x10c175) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ba334658c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae27c4c897) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17a2d44e83d)) (.fork (leaf 0xfa1742a81d) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13224444809) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e234466851)) (.fork (leaf 0xe21b43584d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c22844e821) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x153876)) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1b21842c855) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61cc3583b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be3446784f)) (.fork (leaf 0xf21a433829) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17e2844f81f) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ca33462845)) (.fork (leaf 0xe619431843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1d239c728c9)) (.fork (leaf 0x11318f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xae15429813) (leaf 0x72064)) (.fork (leaf 0x1d22c454889) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1626bd296)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1d439865) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x19e334658c3)) (.fork (leaf 0xd219422825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2b7)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742d855) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e639c71863)) (.fork (leaf 0x2022043c871) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c2344678c9)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1c22844f821) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x176ee62a2)) (leaf 0x1722d454839)) (.fork (leaf 0xc21642b819) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21a433865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619c32863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13e2444788b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1de1bc35867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x87)) (.fork (leaf 0x15229c52889) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 50 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x14e86c)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1ae15c29817) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xee1cc33857) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1a23346284d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd259d338))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b22644b889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15623c45883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b635469893)) (.fork (leaf 0xda1ac2682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c629451883) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x15587a)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1021f43d85d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d21e434865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3945a875)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23a473869)) (.fork (leaf 0x1a224446889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1cc31833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11620c05803)) (.fork (leaf 0x1161ab) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15e6b5568)) (leaf 0x15a2944682d)) (.fork (leaf 0xe616c29813) (leaf 0x15222414809))) (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec39863) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19231c62889)) (.fork (leaf 0xea19431825) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a625449883) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1568fc)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3184b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844f89d) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14f8ee)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23746d89d)) (.fork (leaf 0xee19c2b837) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a23344684d)) (.fork (leaf 0x1ce19c31827) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b22e44c889) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023045f8a1)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1d239c63867)) (.fork (leaf 0x19a2444688b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b635c69893)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023fc78881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 49 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1656c3298)) (leaf 0x1e22c456831)) (.fork (leaf 0x1ae17c2c857) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1ea1d432855) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ca1d432825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4768e9)) (.fork (leaf 0x13e2644b893) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x17a2d45683d)) (.fork (leaf 0xfa1742a84d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18624c41803) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1a233464851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x14227448821) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a6ed2a4)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xc21642a849) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d21c434867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4781f) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619431823) (leaf 0x11d88a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10d18f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xae15429843) (leaf 0x5d03a)) (.fork (leaf 0x1d22a452889) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x161ebc296)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d439865) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1d234464889)) (.fork (leaf 0xea1a432825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2744c895) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2b3)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc21742d855) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e639c718c3)) (.fork (leaf 0x2022043f879) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1a233c66891)) (.fork (leaf 0xd618c2582b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227c48821) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x173ee02a0)) (leaf 0x1822e45a839)) (.fork (leaf 0x1b21642b855) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842c821) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ce31c53867)) (.fork (leaf 0x19a2744680d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba354698c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x85)) (.fork (leaf 0x1ca2d452825) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1696cb29a)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1ae17c2b853) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1dc39857) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba344668c5)) (.fork (leaf 0xd219c31847) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1422644b889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x11e23445883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x110a1f)) (.fork (leaf 0x14e29451883) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1816fb2a8)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1b61742d853) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1be36c6789f)) (.fork (leaf 0x102a03) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21a432849) (leaf 0x12689c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe619c31843) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14224446889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235c69897)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14b8e6)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xea1642a815) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61cc31853) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a232462889)) (.fork (leaf 0xea1b434865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1578fe)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ce39471863)) (.fork (leaf 0x1021fc3785f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde1ac3184b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c22844f899) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x150870)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xc21642b855) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e43a869) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da3746688d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e634c59873)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a631461883)) (.fork (leaf 0x1021842f851) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15a2744888d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c69893)) (.fork (leaf 0xe21bc3584f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x14d8ea)) (leaf 0x1762d459833)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xda19416825))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f636c698cb)) (.fork (leaf 0xf21dc39837) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x19a32c6284d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x122814))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee3d479873)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc217c2d857) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19224444809) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b435865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17def42a6)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1b21642a849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c237c6789f)) (.fork (leaf 0x1f61ec3983b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21a433849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x10f1c5)) (.fork (leaf 0xe61ac33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x10813d) (leaf 0x1d239c72869)) (.fork (leaf 0x12223c46889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c436831) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2102202402803004)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14c868)) (leaf 0x1822c456891)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be3746d8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x19e3346588b)) (.fork (leaf 0xea1b432825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1de39c6786f)) (.fork (leaf 0x16a2744a815) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2bb)) (leaf 0x1822f45a89d)) (.fork (leaf 0xba16c2681d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ca38c52865)) (.fork (leaf 0x12622c41803) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c234467891)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x128820))) (.fork (.fork (leaf 0x10314b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844e899) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1776e72a2)) (leaf 0x1722d44c839)) (.fork (leaf 0xf21642b849) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xd219c32829) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x101147) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0xce19431843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x4f01e)) (.fork (leaf 0x1722a453889) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(start h 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x16bed029c)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1ae15c23817) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xee1cc2b837) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ce1a433827) (leaf 0x123816))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722644a889) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x118a2f)) (.fork (leaf 0xbe16c2781f) (leaf 0x11a804))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1962ac45883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c62ac51883) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x184f022aa)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1b617c2d853) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021f43a83d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21a432829) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ce33c63847)) (.fork (leaf 0x1c61cc35863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c54869)) (.fork (leaf 0x1a228448889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e61d439833) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x14620c11803)) (.fork (leaf 0x1da2b4558a5) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 53 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15e6b5294)) (leaf 0x1da2b45582d)) (.fork (leaf 0xe616c29843) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61dc39863) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1151c7)) (.fork (leaf 0x103163) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239454869)) (.fork (leaf 0x12e25449883) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15687c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x116a2b)) (.fork (leaf 0x1021f42e83d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61b435863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4e891) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14f86e)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3446684d)) (.fork (leaf 0x1ce19c31847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b22844c889) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023045f8b1)) (.fork (leaf 0xbe15c2781f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239c638a7)) (.fork (leaf 0x15a2444688b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1da1b42682d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023fc7e881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 49 6 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 54 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x164ec2582)) (leaf 0x1622b448831)) (.fork (leaf 0xbe1642b817) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6985b)) (.fork (leaf 0xfa1d432855) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1b432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4778b1)) (.fork (leaf 0x10e195) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x63e)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc21742a81d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea39462865)) (.fork (leaf 0x14624c41803) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e2344668c9)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844e891) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1528f4)) (leaf 0x1161b9)) (.fork (leaf 0x1b21642b819) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be344678c7)) (.fork (leaf 0xe21a433829) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x109147) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619431843) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1aa3144a855)) (.fork (leaf 0xde19c2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x5a034)) (.fork (leaf 0x1722a452889) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 51 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(finish h)⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 57 1 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1616bb574)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1b434865) (leaf 0x120890))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x18ff1862e)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e639471863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61ac3184b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1181f7)) (.fork (leaf 0x1c22844f891) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1736df2a0)) (leaf 0x1822e45a899)) (.fork (leaf 0xb215c2a819) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021e42c839) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3344684d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x124898))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c634c61883)) (.fork (leaf 0x1021842e821) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c63867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1bc35867) (leaf 0x12b826))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x5)) (.fork (leaf 0x16a2b452825) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 50 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x168eca592)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xbe15c29817) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf21dc2b837) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13225c4a889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc217c2b81f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239c718c7)) (.fork (leaf 0x1922a444809) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ae35469893)) (.fork (leaf 0x1da1b435865) (leaf 0x129822))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10ea1b)) (.fork (leaf 0x1141a1) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1548f8)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d21c434865) (leaf 0x12681c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1c61ac33863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23a473869)) (.fork (leaf 0x1a224447889) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3646b8d3)) (.fork (leaf 0xee1d439863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x640a813024043084)) (.fork (leaf 0x1762b45582b) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 52 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14b866)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xb215422815) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1b235c6a859)) (.fork (leaf 0xe618c29833) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d232463889)) (.fork (leaf 0x1ca19431825) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x15787e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf61bc35863) (leaf 0x12789e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822844f899) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1706d929e)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x106a0b) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x19a3144684d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x103145) (leaf 0x1e638c59873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19631461883)) (.fork (leaf 0x1021842f85d) (leaf 0x11b806))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ce38c63867)) (.fork (leaf 0x19a2b44688b) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21bc35867) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023f460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 50 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 54 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x165ec4586)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xee1642b817) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f637c6d85b)) (.fork (leaf 0xf21dc39857) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x19a32c6288d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15224444809) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233448851)) (.fork (leaf 0xe21b43582d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x340380600a113826048020) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1538f6)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xf21642a849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21e434867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xe619431823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x10213d) (leaf 0x1d239c728a9)) (.fork (leaf 0x11518f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c437869) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x73066)) (.fork (leaf 0x1d22e454889) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1626bd578)) (leaf 0x1622b454831)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d439855) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ca1a432825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2b9)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d2394718a5)) (.fork (leaf 0x2022043c841) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1a233c64851)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1822844e899) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x176ee65ca)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1b21842c857) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c32849) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619c32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2444788b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe214426811) (leaf 0x4e01c)) (.fork (leaf 0x1622a453889) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 50 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14e8ec)) (leaf 0x1722d452895)) (.fork (leaf 0x1ae17c2b847) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1da374688cd)) (.fork (leaf 0xd219c23827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1422644a889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1161bf)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de3a473867)) (.fork (leaf 0x19623c45883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43284d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15629c51883) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1558fa)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1b61742d81b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021f43a86d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d21a432849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3545a875)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe61ac31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c64869)) (.fork (leaf 0x16228448889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61d439863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12620c09803)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15eeb6294)) (leaf 0x1da2b45282d)) (.fork (leaf 0xba1642a845) (leaf 0x19222424809))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1d432863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1887092ac)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b616c2984b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61b43584b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x16f6d729e)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ee1dc33857) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63cc59873)) (.fork (leaf 0x17a2844e895) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023045e8a1)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c53867)) (.fork (leaf 0x15a2744688b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e635c698c3)) (.fork (leaf 0x10216d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 49 7 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 54 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1656c3584)) (leaf 0x1762d4598a3)) (.fork (leaf 0xb215c23817) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f63746d85b)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ca19422825) (leaf 0xce595242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ae2644b893) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xba1542681d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x18628c41803) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1c234466851)) (.fork (leaf 0xe21b435865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1822844e821) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17aeee2a4)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xc21642a819) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba3344e85d)) (.fork (leaf 0xf61cc3585b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be3446788f)) (.fork (leaf 0xf21a433849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1aa33462845)) (.fork (leaf 0x1c61ac32863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x11018f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x6a054)) (.fork (leaf 0x1722c454889) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(prev h 51 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x161ebc576)) (leaf 0x1822c4568a9)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235464859)) (.fork (leaf 0xf21d439855) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1d434865) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3345686d)) (.fork (leaf 0x1aa2744c895) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2b5)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e639c718a3)) (.fork (leaf 0x2022043e879) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1a233c66851)) (.fork (leaf 0xf61ac2582b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1822844f821) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x151872)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc21642b849) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21a433865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19a324628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44680d) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea354698c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 50 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1696cb594)) (leaf 0x1ea2d459895)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1dc39837) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1a23346288d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722644b889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfe17c2d857) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15623445883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023f4768dd)) (.fork (leaf 0x15629451883) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x181efc2a8)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1b61742d84b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x104a07) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21a432829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x19e31c61847)) (.fork (leaf 0xe619c31823) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16224446889) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f1ab) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x160eba296)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1aa1d42c855) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61cc31833) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b232462889)) (.fork (leaf 0xda1a432845) (leaf 0xc8589310))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2744a893) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x18bf102ae)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021fc3783f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61bc3584b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x14227c4c821) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1508f0)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xb215c2a849) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e43a859) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3746684d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a2544681d) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c631461883)) (.fork (leaf 0x1021842e859) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19a2744888d) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e636c69853)) (.fork (leaf 0xe21bc3582f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 50 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1686c929a)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae1642b817) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21dc33857) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1da3346588d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x122894))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f63d4798b3)) (.fork (leaf 0x115197) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15226444809) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x10e1a1) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17e6f52a6)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b21e42c855) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd619c31843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14224447889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c428831) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x610a212422843084)) (.fork (leaf 0x1762b4558a3) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 52 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14c8e8)) (leaf 0x1822c456831)) (.fork (leaf 0xbe1642b847) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ea1d439855) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x114a27)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2bd)) (leaf 0x1822f45689d)) (.fork (leaf 0xfa1742d81d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d2394628a5)) (.fork (leaf 0x14622c41803) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1e234467891)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1288a0))) (.fork (.fork (leaf 0x10614b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1422744c821) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1776e75cc)) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b21642b849) (leaf 0x20238440861))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d21a433865) (leaf 0x12581a))) (.fork (.fork (leaf 0x104147) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1aa334648c5)) (.fork (leaf 0xce19431823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3746a855)) (.fork (leaf 0xde1ac2782f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x5602c)) (.fork (leaf 0x1d22a453889) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(start h 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16c6d129c)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc33857) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x123896))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1b22644a889) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023045f8bd)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e635469893)) (.fork (leaf 0xda1942682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1857032aa)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021f43685d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de33c4784f)) (.fork (leaf 0xf61bc3686b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23a472869)) (.fork (leaf 0x1a22c448889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x18620c21803)) (.fork (leaf 0x15a2ac5282d) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 53 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 60 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ee21e4c009174a2c6c5c18bc0878b2d7c5be83ae8787214c1dcc85107510ed64c28c9513110ebe5ab8ca916a50eae54a8a9704d90ea64ca898f04f107460e88a9704d90e9650383a4874f100c202825c874b282413c43a3870209721cfc4ed17d613f45f48b77073d0e860a7815104dd0e7e4718ae915510e764d789b304d90e6e20083ff04b90e5604b811c87170fd41f9825c87130f441e9826e870b424c851431986323b921bfc3191dc50dde18c8ee086e70c6476f437186323b7215dc2bb1bd90dbe15d8dea86db0aec6f4436b8576379a1b4c2bb1bc90b9e1738dde86cf0b9c6ee436585ce376a1b1c2e71bb10d861738dd685d70bac6df435d85d636f21adc2eb1b750d261758db8868f0bac6db4305860a356a1a2c3051ab10d0e1828d56867f0c146aa42e985d234d2177c2ef1a490cee1778d2285e30bc468b42db85e23452166cd07059a0b6c67c4337859a33d2199cbd911fd0cc65ea8720865f2f64371432d97ae0d6a195cbd3069106765e9819c83372f4c0cd406b97ae01aa194ca35193a28e2193c9c314de28ca192cbab11150c861fd825c863f1e443c98bf6863b2fa44708ae9155505160a28bdc86373bf447e8efe86333b640008eda862f08cc5f0430f97ba05040168146860f0a144db89cf17ce0bce04b809285db0f94227834d088d0bae6d982a51b690b9e6e98dd5037b06f45f042d59b8230bc6e142bd9bde37c40f8c1f117c10aee6f082a91bc5002e6b0800b05fe0c146cc82bb1a96356c6b6800b1b3636046ba42bb9b16362469e8c1b1a7d002e183830f060a357417f8d4f05e634ec1778d2b05da0af416a82e705d60aec00590a1213e32ea005c00b19910aee15d8cd685d70bac67042e785ce33ba16ac2d519fd0af615e8d0e85db0bb468e430f9ac235c2183cd851ae90b361668ce305063392166c2cd19cd0c166a882a71aa50bfe17482f31a710ba617f830505d20b6c1668d091a16340c67b8cf919e6339c0968ce4860b0bc468c42ff85de349a179c2f305e20bb468d42f385de34a2178cd110006344a177cd1f050a3482176c2bd05d2343215ec2d5057a33f216ac2e705aa33b2173c2eb05ce337a175c2eb05da427c84e8cb885db002c66342eb85763352174c2bd05b633ea15ec2d5057a33aa16ac2e705aa3372173c2e705d2427484d8cb685d3002c66242e78576334a16dc2bd059a33a215ec2d5057a336a16ac2d505b6426c84c8cb485b7002c66142d585763342166c2bd19b20b3416a9097212a32c216ac00b197d0b3615d8ccc857b0af41669099212e32ca166c00b19810af666782bb97ae332a005cbd3197900260048c6f00150ae60048c6d00150ade0048c6b00150ac60048c6900150aae0048c5f0015001e0048c47001500160028c07000d0aa60028c05000d0a9e0028c03000d000e0028c01000d00060008bff00050a960008bfd00050a160008bfb00050a0e0008bf9000509e65ec8bd517e509be5eb8bd317e109b65ea8bd917dd09765e98bd717d909660058bd10011094e0058bcf001108ae0058bcb001108a60058bc90011089e0058bc70011088e0058bc50011085e0058bc3001108565de800a84272e5400542039642002a0fdc915000d0786489800683bb244400341db921a001a0e9c90b000d07464698002839f234400141cd918e002a0e5c8c30015072645f800a838f1fac00341c58fd2001a0e1c7e7000d07063f28006837f1f8c00341a58fba001a0d1c7d9000d067e3dd800283331edc00141978f6a000a0cac745000d06463a18006831f1d0400341898e7e001a0c3c73d000d061639d800683071ce400341818e6e001a0bfc735000d05f6399800682f71c14001416f8dfe001a0b3c6fd000d059637d800682c71be400341618dee001a0afc6f5000d0576379800682b71bc400341598dde001a09ec6ed000d04de35c8002826b1adc001412d8d6a000a095c0070d660012094c0070d62001208cc0070d5e001208bc0070d5a0012089c0070d560012087c0070d520012086c0030d4e0002084c0030d4a0002083c0030d420002081c0030d3e000207fc0030d3a000207ec0090d36002a07dc67b001103e6326800881ef17b400440f5899e0022079c4cb001103c61b9800481df0dc400240ed86de0012074c36d000903961b5800481c70da400240c386ce0012060c365000902fe1998000817b0cc400040bb865a000205cc32b000102de1948000816b0c9c00040b3864a0002058c3190011027e0e88004813b073c0024095839a0012048c1cb0009023e0e48004811b071c002408b838a0012044c1c30009021e0e08004810b06fc002408383120002040c185000101fe0c0800080fb05f4000407b82f6000203cc0c3000901de060800480eb02fc0024073817a0012038c0bb0009018e05c800480b302dc0024055816a0012029c0b3000901460588004809f0244000404981160002022c089000101060428000807701fc002403980fa001201bc079000900c603b8004805f01d4002402d80e60012015c071000900a60188000804f00bc0004025805a0002011c02b000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x141ba454b8a962faa2a8c55117d5153e2a78bea846b08d45f0422184422f7a10dc21b17bd087610e8bde843f087c5ef463f854a1efa191c007064518de5558be88c6b2ab45f4462f901e2f7a316c80917bd18ae4088bde8c53202c5ef4627955e2fa2312c2b91771188e0048bc08c4321145f1461f954a2fa20a1c14317b905060a08bdc859f0b3c5f2461d8ef22f7230cc2850e0d185e3be8bdc8c2b1dd45ee45fd8ef62f722f9c88917c917c63bb8bdc8bdf21fc5f245ed80121a4a2b0c5610ace2fd21adcc9b12b50d0e5f48b0f0a2a1412026c04d0dae2f7a178c35b0686369c6d48d9f1b3a35d45ed81571b12363c6bc8d6105e10d0e1a18d751af2358417845eb888a0f5c228844d04a209545fa421984322f7a1c6c38d0726097217fcbeb0c8a2fac0dd82fe81b7037c06d825c8bd32f840f581b5062d179e5198c9b147115ee2d0859f176231542bd45e197c206bc120823c8bb72f741858061028110262048be88bb329d448d89888ba300243328692828f051c5ee45c7942a28645fb45c18b4231542cf455d8aba34122a3c54720cd16fe2a3906486870d0c6ca42bd857a34c229cc5391a8116f6056830b050d16ee5f388e514c2279a1eacf4f07aa3d422dacfa114163e8a2d9c95f12ba2c3c5ef804d17b516c6187826e8b5f249c1c78a348b5b001413745a79d6e0c0475a45a59d12399473645959e9e265c7a8458b97b6047460f811a8afb2244440457b924e28ca2bccb1d0bb22faa2bbc1bb0aa115d603e807b062d01a603486e117b915ce24d84ab08020ca2299c3a90a6609e211dc23b17c115c65b18b5f17ed15962d08c510b310c4e2ef81d90b490c06180856506262f822b2c8b717b90c061808be48abf2f9416c82c885ff178c28d42eb85061afa174cbe3109a321442442e797c62d9c3e48844829726e44da826c828b2f740a28c1902950b56228844d17e90aee51b8ca11465002e16a855f05760b9c1778dd105d6002c6b082e91ad235d46be400b9aea0bfc6c08d97001636c22afc1e71bf50b567088e0f0abe37f416a8dfe8abf0bbc6e6836706de0d760f38df885df0d742af83431b2e0bbc17f8d828abf36b41a18d931b12362c6d58d9f185636721a1c2ef1afe3584178c2cd1ac90bbe16682e91ad50b361a1855f0aca0bbc178855d0599159615e8d328abf14e46a1455d8aba2f7468086e11a05157668080691a05156e76180071d89156678580051e19155e78c89271e35154e2a98bdd1fae131c7ea45539faa2a047eb454d97d240ec58890388a8f2fa4831851520c10d1684182b921090c16845800921190bfe1748d6f060a14e417f8d4a85d30d142a382bd05d1151e29c8d46857b34b45f18d2f07e22f6a0f3cdef03ce37bc15e8be50fe637c20f3cbdf03ce37c218dceff06362fac1ac8efc8a8b10041368923146515065f18b670fa2211229fcbe10bae14ec1eb853d8362090411d453b97c2091402d83ce8a7334f40578d3e846f3d247ae8f5f1e9e3d447a18c571e7508ce5f08233010e08da29bc353071a0cd2299c8df12bd14c652e8a5717ed14be5f187d117c62d9c452884a8a5b212c5f1452b8fa2212a294ca831205149e80e8565203d14965f48aab19262ab2291c3dd10a610b2290c9e517cd0f7642b885b07510f661ee83d904dd0a6e1478287014a09bc14d829517e9147e052826e87ef39e473d885f17c50c861fb83208a3b10fc07184448a370d5c2a4451997be078c2dc821a8a2f20345ef41f183e21fcc5f2451596f22f8a289c5a90b6a2fd2288c1b9050d01a60348be08a1f033c069825c8a1b13ec27c825c8a1716ac2db8bf48a1326944d5827882ff2f743bb817f0ee9141e4f38be68a0b2a9c5f44503a03a2bb480f44fd8b42314c2cd44eb8aa630cc2a641b3836613a614e828889cf29a45398bf689cb2eac4e68a32854739e41518e7a89c7207c4128bf68803273420044e197ca1fbc419888089bf2e1c1f68bea89bb247c13644d99396136226dd0690c9241aa26cc91f1469135e618823889ab38b472144d394ea28fa0a4c14917b9134627684cf8baa1662266c9ef17cd132e27684c98bae1662164c2c917c912ee5f0823d18660f3a257cadb192a2b7a21dc43b17bd12963f784a18f8e1efa0bec17d030a1de224fd04d0562413a24cc17d030a1dfa24acc410591122e5ee82fd0295121648d8a3a89033e8422a8fa288fb3dcc7c444759fc20aac7f1446da0da11b2238c8e517d111be5d5891b146d10d621a907688db10d483a446995ce2b945fb446797062df45fb446195ba2faa22ec1dd03f6255222dcba7170622d45e0445991d22fa222bcbeb15b232bc56e443b838606fc404443997c2177c1e7443794222fda21ad071056e41ca219c835106609b201ac03517b5100e48d8402847b08f45f0443194ea28da217cb0f17d110b64c8899317ed10ae47e8bea884b2dfc5c28bf6853339e414c8e7a8823260c64c8980881b2f7c404895903860ea2204c8e516ca2a9a165c2cb17c90b1e1638be4880b153c62785508807270c5378a3c8803272c13642d197ca0c0c16843fb85a22f921f9c279075223bc4c443f181361c7c5f343ed97c206ec2eb831687470e1c1d143e1837615221efc82f07b72dac5a843c3878623221ebc453089e09ba1e9c4510c66110a1e7c23717c10f365cf8b63162a) (ReplayFast.packedGroup 6 0x1a0a397ca890e5d1cfe06b870884a318f43248b4e8497092c12883d68e7b09840c5473b95d22bac13c46998e4a1a6239cc4f309da2fa45b38b508e6f236c34d47338bf61cca04dc09b17b51cd618082fb0ca90a461478c1d0521135e5f084d7079d1cce3838b508e630e0c06a87028e5f237434d472d8b3630ec2d1472785ea0c345fa4723867a0cd2390c03d01aa075c019471f86aa0cd238ec26b04d2097238dc30105f617ba38bc8b3111a195238ac241048a0f5a388c2d905ca195227bc1b50c9913d627b84f504b91c3e120824504dd038607084b909251c364a4894f0a091c2617d82d903aa0b4a275c4eb17d51c1e28a8be88e0b2a1c5f44703807e07cc01946b191ea23dc5f585d709e21ac2380c4ab14c22f9a37fc3970732097237eca8f152209b237dca8f0d6b23cc34146b39f5e3ec42408f951eee3e021e6cbe7148e141a15cca4d0572228c1e6412597b60494609811e8d632fac32281b90a911abe04c81208d5b3ff480743739fe23f341b946ab9f4e3ee2354cf7d1f2d1a9e7be8f908d4b3d547b546a39e563cfa2adcf2b1e89155e2ad85568d4339fc74a46779cfe3a6a33ace551cd10da61b48e4283cf079c70f45a79c06387a2bec1e71c3115667018e1886e30d8c35a8fba86c70d8c3598fa886c70d8c3588f9286c70d8c3578f7e86c70cec3568f6c86770c6c2d38f5686370c6c2ac8f4086370c6c19d836306e23bba18dc31b1e590cee2a6833b0d563ab22a6c38b0d523a5a1c5c38b0d4e3a021c5c38b0d4a39aa1c5c38b0d46395a1c5c3690d4239121b4c36106d238ba1b0c1e706c2386a179c28500220e2c17941e7868e079c702454783de2f940ec81f50afa2f7a049c285019e025c1318092894b0a94548883309490e1658f890086bf2ed43d8431597661c8a0d3c315034d0b6e33b835e80df19dc03741a18cea06820bcc67502f10b361668d8f05b615346d24347859a0d1c1c28d90893f127c2a346bb893e1aea35bc6b70d751be680d902a8def406481546f5a03640a2379d01920511bc67fb90088ddf3fdc80346ed9f8a0dfa375cf9f1f691ba67cf8fb28dcf3e747d946e39ee63e2a370cf751f111b5e7a58f608dab3d347b046d39e9a3d8a367c36d1e6d0c6675083188d9b3a8c18c46c99cea3a2a363ce771d191b067268e608017002c71d46bf801638e2166c6bf059a359a35fcd631af50c1683d830486df41e41824367a0f641fa1aed07920fd0bbe1778e22866f0bbc710400b85de002c71242f1866e381a177c6bf06ba0dbc1b382f105de373a35fc3371c191af619b8e08860b41f41824435a0de10d22a3d05f0a8d1aee82e85468b7f416c2df46b9a0b216fa24fd037093d1ade81a849e8abb40cc2ae4553a062157229cd02f0a710dfe7e9837e86ef3f441bb44759f9e11d42a98fda88eb11d47f346b59f4a1ace7c786b19ef61abe7b486ad9ea6169e79e855986363ca21b6cef906d90dae77a836a86cb3bc41b245579dda0d8a18dc3710aae1564775831b1e0115662ac8f0e8aaf155c78e43199d660c621a4ceb106910cfe757833e8ab73aac19d43718d560dc42ad8ea90b4e3ae22adc55b1d8d1aae74986a99cfa1a9e73386a59ca61a8e72086a19c560da670b836183ce38021a3cda305b5079e2a681e706d20d846e28da1068d079e0f38df28a9b36341c2cd631aed0af667982bc868b33c415e4305870a0c141a29088860b0c148484385870a15341a290868a9b0c14847449f893e412c2a69040893f127c82a455d8aba41242a6903e8abb127c82945398a72411c2a6903c8a73127c828437f86fe154c7ef437f88ea3faa1bbc3770aa63f721bbc4751fd10dce1b985531fb10dce23a8fe486db0db41b9831b1e110dce2ac8f1686db155c792436b86d60db418d8f0686db156478a436b8aae3c8a1b2c36506d60c6c782436b8ab23c4a1b2c5571e410d8e1b1836506363c0a1b2c5591e210d8e2ab8f1e86330c641b185a71d810d8e2ad8ed486930dfc1a485a71d7d0d262ad8ed0867f0ddc19f85a71d790cfe2ad8ecc86770dcc19d85a71d750cee2ad8ec8866f0cdc1b682f11b920d9219bc1e71bed0b6e16d836b06c60d246e342db83ce37d215ec33f0a720af419d82db066e157234fc7d517c513ce2798beb151a2fa234ed0430af24112263ca81098e2f721e1c007111a0f0a0c5c2a503d606d40c5469b8002248c47a88d48abf2f940f1855e8d330a1438687068a6f000429b4697850a031c05380928d2b2f945d5887e89430a942504693850a02ac0494691850a025c1f480928d1f0a940f481b70315116e5c38beb17120f82004c00908b511765b38a8f16a10d6e0ee81fb06b61172346c445189e111a039c07300a2110a345c4491832110a0bec17d17b9031615380c48a9315245f5468990922f8a343c84717c51a164098bde882b10545f3468380022352158c2b116511a065548be88cff2b845f5467d95b62faa15bc2b7173919ee00289168cf32b5c5f5465985721a12090c12117b519564428be48ca722045f2465193d22f9a1e4ca7307910cd600083348c9f27ac5f342ab85562a12326c2a50315104e2098be6882f105c5f3441988322f9a20ec41d17cd106e20d8be68c970a14049411b82362f6a092c12517b5047608e8bda823f047c5ed412382462f6a019c283006508e611c8be086eb))) (q (ReplayFast.packedGroup 6 0xf941aa8722919303c4137469181561a42463c6730cd22d42462c49b0956246c51d4347859a0d1c0ab8d8891031fc436f875486872fa446d834288272f9c2098c5908291f8e53a8a3288e72944263847314791ebe5f081b1048208e234ecbe90d3a405c37c88a90f5d1ede34e87e311023d7c7b88f590f6d0bc643f8e1517c22f7c6ff87f705e2387471848c38d3a1eba376c7e30dd90dce44087e306e514e634e853888eb1f8c23a46bd90fe1af22abc7e50aad0d963f28364871721fc15e838b1d350dae3f2836a8d9f1f94367433790fe0cda460c87f05e1079e15e887f03cd0bbe43f82ee863721fc3f282bd06350cee15e887f0fca0cec7b5457d857a21fc2be454d90fe0af42a646f1857a21fc1c58e9486d321fc15e836886c321fc15e8360868f21fc15e8346859b21fc15e82cc8d83002c36046b78d3a1ada24fc69d093d1aee34e86ba8abb1a742ae45538d3a154a377c8810de1190644086ee86ef1f8c1bb437f8fc63f1c1bf45d391023fca25fc8811fe90c4632085d3097e0c4433185ec83f3273451941ed84ba0c841aa843e806f086401b821e83d307a40f6825c83ef07dc0fc825c917f16947288e5890b3217442c8278917b2fac13c873b11e21182215cb1d0b310d661ac842a8243048c60481208fdb23d43f6464f8ca2323c32748bb937a26fc13648b98bae06dc18b480f96ca203a28bcbdf0d0a320c28b4423846a30ec11e43f187e22f8a210c42108460a1a404cbe71ef2120440448b78c8a06ec14448ad8e762a1c25748ab950e1cec31a46bf8dfa1afc13642cf97ca07bc17d82ce915340948138503201a4042453c8e304f1228e15e887f1c2a0da2450c59b18ca16721fdcbe505b2078c1fd489f94de28fa44ec9211137291c51a46d98db21b0c17548998b7207642cf489397c20bec447c1bb0475222e415826705f60fea40fce270fee207c5ef4889886a1ae4236887c910f246448e826c910b2bb42b78bea90f722445f146bf97d22d9446e8504801721fc35f88851c26220c43d800a910b0cdc00548838fee37f2440cfed09e63fba43fcdc117d21a7c6e142bd857a2f6a3f1c7e317b521f6840830490f70bc417747e797ca032c18187e690f32f6c06982d9007a047243acbeb06ae17542a442df85be0d14310486f96922cf433c486397ce1c6450d852089472c0c580827881eb128c2548bf481e703d4079844490c312b4249485f898e29c4224476b8ed62fa242bc351089e1a2a0abcd9f02ae3672428c061109b29d45ee484b8936124a424c8db0a09211e06b8a34908b0d5c25a8448908700f4019484194a2126c51d483f825a18520acc61d02b2185241ecbe904f21d1c47081fb12bd20ee5f48be30f9e1a1c0e38680806b00d402b803284632fa45f1811302321f3c3a381c70a5908b6118822d0aa120de5888be890432f840328be10bc606ec0f68316837f18840df868890331e343c58bf6902f2f9416c81e305951ee61d487b904f1204e2a4855106a2027413747b79ede3e1c7cc87b690230ea413c88e112bd203e5438b52901b18c45fa47bd97ca0bec3de42579c4e095c714480b9c2a1562404cf811f2a3eaa403cbe30d0e320434448058752262a166cd75059920065b38be28fb7013408e434585b21f6c5f142bd868a013415e47ff9e5e3d0a3fece27103638a23fdd01d1606407a3fcc121006204723fbce27049238a2231cfa108c63e8a3e5cbdf0f96206c31547f59ffe40420c4c4cd0312141a3f9c3550a911fb646c86828fd70984131825c8fd3028406247e797ca0b640ea82ca8fcb3b9c22c8ee88fc73f243808fca8fc339e442c8e7a8fbf131c25c83b50dba2f723dbc6eb0d661bb47e086ef06ee1eda3eec7cf15d6187a3edc7d117bd14ae16c8bdf05be14ac5f147d99b3e36740b5817104dd1f5e31f826c8fab070429647c39f0a1f067cc8fae8f7f0e3c3c847bd83de0b1a3ddc0650e411ee6470895a82c318a40b0862a8f6f1bcc7fa87af0f6b400c3d8d01520491ebe35b8553086a1ae41ae846d06dd1eb672c8e6c8f53208c31647a78bae1e4a3d2cb0f17bd1e8e38c89f08f4314140e086268f3f1b1417546178c2e31fc2f8479d91ca058e4ab816312bd1e6e39586188f2707bc2cc479183de177c2cc47898c8a06ec2de478784f207ec0ed861e8f0b2f9c38c83cc8f0724e44a186268f0318840c3852c8eff2fa439d87468efb2fa42dc8bdf0fa22c4c31a45e5876a17923bdc75f087d16ee5f38b770b751de649d89350c4d1dde06880d504b91dd6448875711151dce2bc85df13010596052828900ea01c4091415f97d218d439d815f02ca18b2145c28b18620a323b7c26b04d21bfa3b6c72704751dae3e78b030c3d1cfe132873e8ed32f6c0218171023d04be057812f0c291d9e0ec84c88ecb05d40b98bf48ec717bc64386548ec3077c12e475f815e02b430a475d89720334249475b916622d4234475982fe17c40b3873a895f12bc5f547578fe21fbc13647558d960baa3a9c1b70c9917965f581bb0c8a0bfc4c4898506b217942a4475185520f5a3a7cbe70e262ddc1e641818302063c30e474d97d22ddc47286808e971fbc25043cd97ce23941e6474984f20ea4478898a8e8f2fa4313863511c21f3c13c41dd8c6a0774282474594862934234433197ce026c198474395122a2c136474191b6) (q (ReplayFast.packedGroup 6 0x6b61078a32827316242bf83ce81db02a432540c7818e032412e4007800e2fa204dc4bf200501f6056819280f72f7c0ef81a8800f01ec5ed80070cce19a45f28bb10bee181c47e8139035a20045f2807d08e21a7c38688b90a0a2f8c5ef89310b8606340258a35136e2f9c20b84a706822364137862111da09145f0407b97b603b400386670cd22f945d885f70c0a17fc304860711fa04e40d6807d00f611c45f4869f11722f7c0c68be316ce141441b884d17c226dc20b82a5080224844e18be3002a2f9448a80c106b209bc195870f0696026c16d85d70bbe0cb248ac68b0892244c5ee84c70e2e28dc3a28b1b001121362f38be10b7a213245cc69f161e14145b38be2912f177c18b47d3912a2c2c31241ad8c0a18240c58be08273199c3348be517622d242f38c9d0cce19a45f28bb116922ccc30385ff0c0a17dc0038bdb11fa182451a8a470d062f9c1f88be30fa601f403d8be90d3e2a1c3108beb035a21ec44b8bdf0fc62f74193885704de0e84021812517d6179c2638445027222e247ec82b17c5136626c8a35124210ca45ccbe10bae23f445c491397d6175c2a4491197d6175c2a8416d8ada2bb45f540ed97b6181c30485ff0c0a17dc334866717ca2ec4003816d01da1f4a479c02f04dd1f4e302860903162f823a9c141183e050a358c1eb0ea51a0e5288a47083103b65a58b49166601ec03e8be517c20ca45288a47083a106422c83f117c62fa42b98a870d3e2c3c41b8beb035a18845ef85d70aa203b4137870f008623b22b9cbe90d3e187a238c459082e11c210cc3590d1505b60b68bda83271114626844282db05b400386670cd22f945d885f70c0e244410c86b108b22f8c5f2882b054a064c5ef88910fa61a0c3108be707e215cc20c46b18c0a18240c58be08327064c34042198c0a182410c86070bee001c20b89110d62181c2fb8007082e24445f488e503551ac65ef819317d22394340441797ce107460984168d072f845f2882b0fa6224415284010c421c4c136891f146a27743588682843323cc32681eb17c106b65f581ad043206b432681eb17c124465f18b6717d105b60b68be316ce2fa2400c80117d105b63348be5176218143048be3105616445ef81df02da064c5f48681192218d22c8c10701fe16445f2416d8c9a05b45f041ab83562fa2487c0ad0889001e333800717ce26dc3348be51762291c194490d97d22d9454381aa920b02b45ee43f187e22f6a0d4cbdf0b7206a247bc4a3000609ba479c16d17c1164644887570ca515d64158b6b16b511ae4828be084332fac04885510bae2f820d5c6811906189a0d4c04b043100de02d826e800f00dc2c886670cd22f945d886570cc218142ff860903562f8c00381b517c1001e5f282a5000e2f9441587630aea0c045f085e70b9e29d45ee82d500b606a2003cbdf17d22d9c5f4801b0af22f842ef85cf0bae1c3c5f5891b150e0b5400388f3080223dc5ee8a750dbe26142378009121106ae5f2846b0355242e2e782d492131d143bc48f797c2016c17c823c91e71f8c2de8bdc90932d9c5ad457597ca224442441ab87ae2f940d5864d031a023c5ef876306020a42235c82b17c5083e49285448353092c11e4037806e19a45f28bb10cae19843028609041e165c4798bdf03520f5c2358be500f62f8c4158763060223dc0178574920f2a3c12d490197c208e4607823a83532f8c5f2882b0352193404688f70ec523ce5f188f302222f94415809b00f611aa479c90107ae06a4326425f91da1e0212dc91f0e81083e2cf81eb17c1044612d825f05a9026e5f288f70caa026c4764037806e199c3348be51762195c33086050c1216242bf820f17be044448488f3120e1d8a484cbe505aa03dc47b876310562f8a483c8f704962f8247bc301047523ce4158be2822301ec088484997ca2d3420087f10ca511ae0c58be088cb2fa413686fd109106a60d48be0835706ac1eb420f88ca2f94107807b03162f82107c64d041e08041088be10472016c0168bdd14ea11bc5ed84ab02351196480864d07ae06a45f0416d80f6062a04dc04317b500de333866917ca2ec432b86610c0a182404d80370b1215fc47985ab106e23dc235887b17c21194483800317d22f945f18b67112e2f6c021822100f6064c34382d502da24245a481dd10b20bd419149098bce08e402d884c920f240432681a907ad23ce3348be517be21ec04d88f70a822fa2235c09b11e6062c5f0446584861c3c23584650a1523ae4758be2920b016c481c30b062d04460c58be0806f026c3348be50c0a182447b89030cd22f9432b8661006e21ec5ef81df17c62f6c02188ed04b6097c16a403797ca23dc04d890503be23cc5f48541006e241c0888bda920f08741228be0920b2f9447b809b17be15045f4490392062f7c43d854117d1240e0ef89010c9a0f5c0d48be0920306341eb48ff950e2e1c5ad48f397c6064c479411f97b6224444b8bdf0086047a47ec02f047523de4158be291e718845b38be891df238c10e48ed9122225c10d48eb90561502473c1ad03be1932471c69f17d123664ed83f10831235646a830f0a3a09ba46bc5951eb107864af816303c209e246acbdd029e028c0a348d3823a018c08f48d187c6035c25a884a919f130c056843e919b2f841eb81b10476092c12682d49197054c0aa8bf48e47) (ReplayFast.packedGroup 6 0x1122516ce79053a39ea512c2fd03c60b64065866905a528861338c8d17ca19cc1674a1997ca19bc1674a159ac22f746c5815706c1284e41b859c939f18f42de43479ac20d1a416ce5b1cda273a133c267105a2f924e0c0ad138128462e98f4690530974055843e8ed31da41374827904e20a41364a0f8a1e157a506cbe70a4232843284a0b91c606a2503cbe7148e1332500c1e313ff16e42ce49fd91961d942f849fb89ea1a3a4ddcbdb02a226ea4fcc3570c8a233a4fbc359130d27d619f8e831d3111ee528847b065126961f2825c90ff025413747e581020a1a23ac43f18b211021b1c3d710ae1114051826e857b269423a887f0fca0af41b18fbe867f269419f436d934a0db22abc9a50aad0d264d283488d9b26943664319934a0c6218dc9a506350cee4d2833a861f2f7425c83e3015a1a3418783d693e3035c48549ef8906122421f49ed97ce09bc1eb8341083527ae32280a5088521661f8861910622f8a1a6c8590521021e1a68334810b021c042821e8df3402c5f58373202a1a7437c8fff11863fec2819024858f2f9417d82c681bf037c03080328cb3186c32c49e997ca19a416749bb97b6010c09243eb87d626ec5f349e789da167a4f2c97903ba071c13c404f83761552024c049009e10fa4f1c6df123629d448549e18892016421f47b58c72191c5ab4497892e0f8c24946e19e5e3d2411b86d31ee21b847c286e71f321bb47d786f312961ed446147c58f8a23ba1edc9b707b5277e5d589c3169d277653a8a47146d27665b38be2910b05b4442826e93af294424e84a7146a26dc5f349d590b22f8a4e9c5b903c6166a167cbe5059e30843de49d19c4e208c71447e18fc22f8a4d0cf4f13423d424e7ce851ca219d2146c885051907160b081c50c55271e523891b14751ab681090230a063fec35646858d0a31d431548f797c61c4c4188620851b05b447b408985fa0a340448286938b17542aa49c185fa0a1a250ca91094126fe5f581bb122526d65d5869e905f20bc418826c8a133d3c2848f5093572f8417d81ef07d926a605684b9087d269675382e51d490bbe1778e151c39268e7b38f6507d626ec5f347d78dfa1f5a4cfcbe90fa223944cec61f195614124cdc78f0f2a09e22fac7070bea2d5a490c0c101c6106a074ca4714a21a0c0748414872b2f6c12e877707290f865f5863b07c11e7e490879e93332f6c253804b0b1525ee06382f292f32fa43408c910c6920b64168be292e7091c1218bf492e32f7425c830e926737fc2d38bdf1c6238cc3fb8e130ab124365f280d705b212565f284950595242e2008a328b6b3eac7d685b51f1a1a9a21bca0d086d229e1f589b717cd09565f48b650e7622ac48687cd114d0936126825507ad1efe33787be8d8f1b1c7328e7091d32fa45b38504914b0fac1f185e68ef7291c4db8a3e8edb2f8c5b387808ea3035c32945159e9e26a47a8431d8efe2fa439d8515190a2ddc31b831d11d209e43a8841c8eb71774485475997ba1d6c3ac46ef97c2114422687150ed919065f4846917ee2dc434045b197ba0c8425c851d0b6112fe31e877a86ff0dfc25f436586fe190219fc33f06c90cde19b8e3485df0bbc71b44bf897e1bba1b9c4bf20090dc623a8fa71f7d0db61b987e5057a21fc1b8436b86d61f941b68f3890270dac79a45d386d63cca23ac4750ba50dde7e1837685cb204c1728bda90272f7c4528be28f0f204c5f5416f97c62fa45ef87d116261e04315852d02de070c3c347e9822624ca26ccc8d09b1007e00f87e882472f6c0a880c7024522b64568bea915722ac5f446bf8d7e2fa22bac9b70ae91176415845c91cf063447347ed92321fb23efc4b50fbd1cfe335873e8e2f1c5c5f246fb938e1bea483c8290e26186239bcb65150e2d42391ca890e6d1c0e1c387028aef2fac31d857685e7003417941d780c2075a1c0c38109de1c8a3cdc9c50f35149e4e5890688e3407480f852708e11ac627886b08c9f193c5f3442388462f823b1c76317c925be41487250e161862397c9b50e5d207e40f8e288b4f1af42d346af8d5e2f6a4b5cbdd0142051a422c3e3108917265c38b58834f069c2e4496996d62d524b3c4ef09e209724b2c82b16a115d65d5857492c7143419a496191ca2ddc4f8480f93622e1c4074953970e0eba4a5cfc106ed24ce4998be8928b019401949338e761f3c34044bd8f9218fa06ec4bd0925036606c80dd04b905265ee8147181e0522376c6ed0c81075e06481d710850cae22c832a92633eac497c5d31f7a11d2494caff203d16be52385ae89c7389c2718e289153175c5f541c5838a09e243ecbe91ff23ffc80b86f90d6e10d443e846d0d7222a42a9462596e618921e3c3c71e75247e7a78c571ea11aae355837289bb248426e491791322f8244bcbe103de225a336c66d17622f9248acbdd14ea1852090c12117b503be077826e91fb39b4741454f97d6175c2a78c4f12210d1e5ed8d75068d1ed625f87b48a7b14f45f048d994ea2f7245ccbe916ce189a44dc2a305322fd23f4c3a10fd103962a480e50aa121365f487cd0a0920064e089c504d91c7e5f48b67115515860a981550ac20e8234fc9c314e2179a302c9b71135170e277871e8b130cf41d9456b84ba143c0194511898e29d418744718ad62fd2196c6450a210b6e73c88591cf5083e5ef82d90435)))) (q (q (ReplayFast.packedGroup 6 0x19fa419ce791cf60a7614e8832917b0c2c0a04753815a0c2c3a941178256045c09488bc93c7090c4f14ab386e64052197c069065d2abe80a837701352ab61ac8474952737fc5ef8be11c2a1fdc54948d791ae12aa555c03d17b52aa67a18aa0950b12e45424aa787c60b5434646a59e76165435241fb87c60b5422441d383f6074a552ce9d06912a8e80e8885203d20a6718846086430c844144aa19eb212aa418cb6b10622d4254ec04b041d2a66154899a952f291c194431f863e1cea549c55909a92a365238a3487a30f441ba4a85815210fa541c4d51cb52a0626a8674934f0f8c28fc3d70a3d14567a78f510a2a269c5fb4a7d8b7e11b253ccf311e8529de7ac84ab1f01141e5b2850694e7119c5ad46a59e861a9228fc449088a0d3c28f4a719d320cfa4f0c26f07120dd2464c44913c22322536c0ad0111299e7cc86eb0d661bb4531c94b0de6026c80a90250aa60e12530c82f07b5296e05685da949f0d4c19a454d8a9a155a4fdc36506ee1ec6379809b0f6219da4f8c8e516ca06222e1d01d036e407a1ffc3ff0b851bc67c18f950b6a1bc47d549e385c2086a4e2c0a30291032603080c90e05268e136879f8dbe0baa1eec6890d0e0b943cf433b87ba0cea370c6e104b911061fc849d01ae124a061c0ad0ea500ee5ee84c714de051c1d0803b018611024b2c89117c5241e13688dd8e56241a326c6a30c991e363c682aa919b282432748c38ea62f72458cb6b12c922be73c82a11cf5228e1fc849d0eb9222642a8bf690fb08bc0a046b591ba1ad2419c2a104dd118e53f8a6d08d1117e231826f1f42117c7d1462394fa188a283c8e50a0d1ede5f4811302321f3c45541d383a61be23d9c8dd0df51eae153827887730ee413c479f91c6087a37cc98718ee262a378c4811eed1b861cd85368d5b2fac80590110d591ae635c846c89b7268c26d86e08dc7136c37c42bd9346293c6b082bc86db268c6b08a4f06d91b0626d887c8d3b136c34e46a59346136c3db468f949e3584451467789b6230a326c9a30d490e2e6b08a4f071517164d186e288fb268c23e41e79ac2079a2becd610af915366b08a4f0a9915ce6b08a4f0de10da66b08a4f06d10d866b08360859b358416644d5949e1352291ca4f0d81002e527800b1c9a398a21ac4db086911b626d846c8957268c7b7446f949e3922230ca4f1c8d10864d18f70877323c43a48c77130d0cee29183b90859071e0d281c708c10c6e52789a31ac20c6c352891f06750e1626d86bb111106de44282a70945038e32282c3058a038c53085d5057e033c2cc838d17d206dc1ab8a8703720e145b38be2836f21d40db8be0870b27143268aed11c625e21afc3d717cd08465b38be2839b22142a540e394c2038a077c645137d038e5f080ef054a143c1aa82c3058a0acc15f80d701962eac0718be90b8a26dc5f38bdd14ea11bc25589cb139a0fac15687a70bae02d42d08837039a046c20d841501f610820e6ca911066040c1f88be305ce2d9c3e4886b0f6a1f5c31a81bd158e244a0dfc7c911d103be06b80cb17ba29d45d5846f123617144e589cd04da278c5f080ef10e60bac49e85e481df0b0c16282b3057e035c0658bab01c62fa42e289b717ce0ab45ee8a7508de12ac077891b139a272c136888117be270c4f18be10f4e175c29e821117c620ac5b383f1106e05fc2f881cd037e0ea42f24211936e2f9c08d804304220f5c34784bb016a143a0e6c91b11022f7c2558a43149a29d443581cd05d61e7c3d5804d128e24f43d9835f02360ed42ec8385116202641ac8333115e00140e98b670e1e15cc11045c597ba29d42f344f5949e35842be84d511060da2210cbe10c8a26ac0dd85d7005610842f688cc834f19dc19f40f794ea271a077c5a10bae2f82071cbe901ae0b145f08a610f4e249c5d580cb17ba1f8c07b8a8715222a3c5f18b67058a0b0c5308be10bae168441b87a7124e0acc07780e301d6039c0658bdd057e273425d840108b202d428781b70d6208ec2a78573040222143b58b0117be0a9c13c87570db103de07b8be316ce0b141618a6117c2175c2d088370f4e2eac07180eb01ce0afc0cd84bb08b202d4282850f11c61ac20cdcb6712c903de16182b301c603ac07382bf058a2eac06980cf09ea18e45f080d70f4e175c49385a10aca20dc3028be707ce106c30980b50c36143c0db89fb0476238c04680f7040217140d3819a89770fac4db841a81e30d5422140e39756298c322807705660b0c53084bb17c203bc2eb80f10476155404a80e2897712ec2eb8be089772fa41628a610586166449381bd14b6032c5ee84a514ea22044f840e380ee038c077826e81e303c404f826e81df00b401c84ba807701dc01d80ee94cb13042f64a63857e0acc5f08a5d83760a4252dc0d701960b0c1598be914b62f7453a8bab0bce26dc5f38a5d0bae2f8252eca5d17bd298627884ef0a1d297e04e80910441297603b8be10a7a1c3c1eb802d0975296e227845f17ce2d944db8a5991ca281a52ac9b712d1247e48f8f3a94a739cc2d2424d86020acc32a424b8496093416a47d5838e1f52527ce3d04ce38fa525c5b90e5922fe7328e71117d291604d90149247248c492826c8ec302541eb41e583ca1d82350c6a10aad024e05583e90125290612e850f07361a4a51ecbe915d206aa223c447183a) (q (ReplayFast.packedGroup 6 0x18aa426c30b0bd11e5e6cf87971b3907864728b6510da078436586fd1099267e5bb899e968f2c3c3e88408968b20ac5d583da933f2fa4587899e968319bc2ce4b3b8c86299259bc82b16632dac4e947998be205fc18f404f8c8a0d5c02744d58cea1a3c26a8d9f1b3a1e6427147c797d22c3c3e38a91081124465f581bb12212cbe54e825d00ca0fb2596c24f04dd25a6415896894c73cbc11b8f4908de1b4c7cc84210dd6298a595c00707192ca653a892305752c9e18583ec920f0adc5fb439d873a241a54ec1f31539022e045809d12012c960de831696470c2c57d4b2190162c7e441882881872f74033830b01852c768168552925324a480e4b1797d21f345758636962b40b43d8477d8e761df218fcae515ce0c7a589c06900ce18524ffc1d913fd1f0e3d885d30f852bfe5bb8af495f718ec0dd828695c72244413865295bf291c26e8a3a91fb396447e8a70862716e4189480b8b4e202c23040c397ba130c061493383e21662378cf8d0de21acc497837712652b2e5f4811902561f340e2861e953b07ac12e4a95896a124a542c82b1122194a50ac9950fbd27de54a87ec93a72d546578b5092d72f740a7896a93532f740668bdd061602b425c88d493433a0c1a44197832e14124b0c5d315c51f0e7a387c28d4b3d1c7c686a491bf2eac52a48d997b635d450a48cd9eba1082352cf270b2a3cbc7ae84210d4921f654e8bde90ef20dc2dc886d91ca255a433cf3b0b2a1932431c3a313a520fe06588d886cf0e0c4e9430586ce0c12117c22f17d120161b28f950de626823cfc919123a2bd21cdcb7707351c8e732833e8c030d241b545bb8f92268a207c7e907510fe61ac88fb13510e6e38c88cc852b06240f084cc845f23942bc8adf17be291c5f085df0bae2fac48d872317b608bc279858d15fe18045f18b770fd20a542bc85df0b1a180447285d717d62ddc27987e9100a0fe431e8a47081e02b425c85bb11be111214acbdd14ea1d2451f871910ce2584413887710da060c3cf422f97b62f8448d85d717d6291c4728adf17be2f8c5bb8aff045e20ac4338afb08fe123c3b78bab09a621f2117cbdf148e246c5bb85d717d617742e781d911ca2b6c4e384c714ea18f45ee830b015a030c030805b045e16f4144826904d60e6c12e890f087e147403c80b904de166c57d82950b6e0b543c2479f907e1e7a402c91b148e29bc47d87a310091806523891b09f613e44728adb138e131c53a863d17ba2f8c18581d7018e2ddc286839b04d6243c565869110c516ee1fc84f909f61ddc48d84b903ae1d74451884b0a1a16ec3c280a907e209e41d4864b12ba180409e89f71509219e5bb891b148e23943c287190f46103c4b08bdd0322060c0ca8a750c3a1a244338a3e8e930ea4589874895f707642cd8afb106e1f741d44b138dba0ed2563c0cb158d2c465828ae50c4d2c361c18a4a95f707642cd8a4b15f5103e1f7849b0eba163431e83ef093612e43ae890f0ede103c30940dd819a0372486cbe503c62432584c4c70ef52c1e4098f468f873d743e14b038a1a184a34bc26b0d2d2bfe5f281e31376243446c46598d4e0dc2171c2e30cb11e8e50487a28e871d0c12d826c95e70d945794afd906e16e431385050382078257dc83712bd2be623e846f15312bde3e48978921f18f44874af584da1d0c3e4850491b3236451d436f87e2162a1aec35d06dd2bce1bb87b095e3367c4cd8d9c958f0b640ea8ac695df0b342ac4ae39e8e2b867ae846e955f012c24e811c8ecb367c3b28d9c93f73e6c35489fa934319dc7d586a3955e4092255caa10956268435182db0d412b7e3368667148e0ca256ecf2714812b6e53789c694cf27c45334ad99f363eba520c55b0b2a2a82512c16b04dd25ee80e828d203d1b3e1b986c08d9b0044009897a86d71b341b5431986320daa2e2c6cd0d9d10d618c86ce86cf10d41b3435d886a0d72210c4210b8927c62108f8688df10847c24337866e11ba177c2ef08dd0d2674f834888c338cc230403b94ea00ea403c7eb14810f7640383dc91bf237c5f345078a0e2f9a4d7c9f117cd1ad64d786b49377099451240ef81de2faa3f4c1190fd1007e00e801e8e6713cc39944ff89e613fa202c40517d504c60348301026217c2440c91d1101239e27888e680d701a4035419d91c60672378c6f11011155e4dd85568b77126c2dd489f948e227a4fdcfaf1f5627ea55bcd9f1b3a2adc3ec4ad785ca0b64329487d97ba0c2c056887d139d2b3642d8bf68ae715cc2ab4a638dda3ebc531428f850e015414748899d06069a1c5ce6510590cfe1c5833e87ef39e473d83f711112a663738f990dda3ebc4a587b1a0162fac5f48ff90a061ec24ddce510ae524ce04d8fff202a4044812902108db154c23647c388421f0c4a5432393760f5a17cc2e105f20c8a10ec21f18120872178c2f108c1176e499846089573d6c25541ed8ed60ea206dc63907f22f744d48355097202b44e7826904d6036c2ed81ec942f099c3c4433386b20cca18dcbe11c2a1fdc18d4a0788a627aa2dfcd9f1b3a2a643ec446d893e14e421a85bf06ce11b418248df91be285c50344ad895a2fd2565cbdd015a030c0348ac9887e23541ac82a90752261a563c30305a52ae604b80ec956f00144cd42218442238c282467f8ea62f72061c0c317b9074e5f588f103a6) (ReplayFast.packedGroup 6 0x113c20b402597b62f9c5f081d90cd22f9441580730c0e17dc2ff86090cce195c3308c670cda105c125845308aa246c003811117ba1c5c53a87e3146e2d2459e8b3514a22934521841507e2025c12e8283007a10040a1802502722f840ec85d709ad04e65f58be90f92100c4bc84270271050e01e8a43149a2f7453a891b03b2210c01a894500d209bc0a182a917ba0ed44c983a902fe22d419d842d17d22b9c483414397d6175c0d885490aa22fa41ac88850ef21762088c0c703ae2ae412e4087800e0972039c073010e2fac1ff808718ce17fc05c89bf17c1021e33686670cd2198432b85ff0bee181c5ea8be300e62f9404380b90b0e163c2cb8111098e29d4537843f015a2f72088cbe1124e20ac5f38bdb082e113c229824b0bce2d2459a8a3714a22934521841507e22fa42018c09008609bc20e8621112222340428979084e08ea043c66d18ce199c3348be50bee181c5ea8be300e6198432b86090bfe2f6c20b8be717c2092c0ec891b02222cf45a4833506aa021c1ac882b042a19b463386670cd22f942fb860717aa2f8c03986610cae18242ff8bdb082e2f9c5f081d90002021c0d58111139a0cd42298b2d1236165422883dd1f1a0d5480583591e763a3c7db8757049a15e42bf814310de010c0cf826f04da0be409b8bdd14ea1dca10ac6530bde224444a888d0602085418081d9089a17fc30486570cc215e42e7814310de010c0de829a842b08ec0de86790cfa08545f484690e8a0bda213c46906020f2220ec8e30fa2087a201c82b11da18842a088ee85ef29a451b424d97ce12047bc83470d7a0bbc70a8e1d1052397c5498e5b1ce6169400586c7154a0dac36b847d0dce40b448b8be91ff23c9c28186ed0ba61bcc7a38f5d08de3e647d7894b013640548128553093e0c1453e8539204240447ff892f10122a847a18f2f071629c20a1c57f13c61d6a088cbdb066a100c20e8427083e0f740438be712361f8c5ee811117262f82088cbdd089a11445f2882b07ae0e8421481110086050c02d8be08287050c12682f70a15093612688ed03b22f82214cbdd0646235418087108807294419443dd8852105c5ed41ab802a003c00986e081672d9c47f40b18d5624bc559846c80e719a45f18bd517ce181c2fb85ff0c12199c32b8c670cda02c45ea8be70166181c2ff86670cda102c48d8073064e1a2a039cbd517ce19b433385ff0c0e102c0598c670cd22f8c19c8be900e62f6c04c891b07e22d9c22c8be510562f7434f871710be1f8c2218a3716922cf40578a4d148620ec5f081d90e1e06ac2bc857f0bae0f745f58b110e92002456641ab97c22f7426b80690c2a0c0445a823b037a26fc0dd8745095d02c65f48b67067202cc22c8be51056246c0d580b30806114c203833917c207640568bdb17260a2c185826f0a76010c3ad80b10b1506ae5ee871714ea1f8c5ed8a3716922cf45268a430d06114c22a8be103b21c3c4df8b11107222d43a28641035622e44718837043920e65f48b671622290c5268be5105619541e487451072190200fc01f052e0a7c5fa4bed835e1bba47fc9c311fd2c4e41b859e907320e448342f983b21c3c2cf821d0b9e1d6c04788cb05f101ce0398bed0d1501ce5ee869f10be01cc0c980af17c2076438785df09ae017c589826f060206bc11d4bed938629bc2f34bd997c207642ef8b8088071a2c341840297af175c44c4bd58cce26dc3368a4706511ab65ee80ad06162e4c46a446da016400480886ad204e11b25e9c91b0ef51f563c087d504f123de5f18b7711ee1bf2426cbe10bbe019c4264bd18542007a03bc07700a611120f4c1e912892f3e04c868296431af45f08e151c3a2c825e6c01d002e028c1eb84449193114c051814f018913ae46484ea97970d1c35e8e1d10520e2a5e4c4f109de1dda4f1c9e317bd2f1e5f5835509de03ba5e2c83708112f0e81283858aa60e125e0cbab136e2d4206ec49b01b92efe5f0823b01ca1c3a327c3f1012e193a5ded00b15824032110cbdf048a010c1104bbb8bae13b42e04bb997ba1cec18f86dd0be12ede0ec85cf176b16ac2ce45338b9e16720e0c5050c4e07042994bb38ece2faa352cf3b10261a925d7c4ef0ecd2e76493895c938b2f740a789c4973739942b94a0594f61ca450248bd97ba029c45e421d843a2f7a06fc25d0dfe037a5cccbdd1b16055c2be4b9797562a5a5cacf2710cd0e1635d83850d722ec41ae474f97ce26e43a7474191ea1d024fdc46f0dd227ea489c4ed12252cb67138e2917c2095c5964b93835e16f25c6c3eb07c628d24efcb8713bd2e2e1eb84169713099c1634b85888a131c4c04b81848a017c26b4a4997c62d9c34349078ae2241a312ca490c490e7e1cf838f1756249c52389b714692dfe4db8b36933f267c5f44b7b961e21b25bcc75715092c965b28b2496e710cc1284b4183de2d02592c6fd16a12b6e52384dd14691afe4d68ada8a4b0c04592439f873e2f8c5d589b7116213cc5f18bab073e26dc59b82fe873f2f8c4488be916ee1f4447b839f0fe21fbc58786be873f2f8c5f4889111d62f6c38c87d117562a143348b0f0f2213cc27c84fb0c1e0e7c292850f0e1207125b7ca8717d52db623e86e696d312741d380dc8c472e2c3114b63835e09ba5b0c63111952d7e0f8873507d92d760ec8b598e1e08fa315c8910fa2))) (q (q (ReplayFast.packedGroup 6 0x8ec236887e8bdf249c17045cf8dfa23a22d2c4f30a1a20bc5a8459f97ca1d5c571407980b62d72038cbe50cde2432028c07100a20a2202cc07900b20a222cdc4590829165e3e688aa8b1f07645ef458790562d9c5ab43cf867a105202fc05f079d15fe5f083030a7507f60ff81fd0239082e1058207023915460a786ae8a832f840f785df05f613ae26b823b00be2d8a26cc07900b20a4a239c459083511b611d802f062d115653a82ba846b30d411a4429961e2f7c0f282e08833114c20c4427837a0c5a20bcbdf0b7221f2205cbe90fa22d9c0ee440797ca2eac415859115c5100e5b28bc087ff2f8c4158be30fa222443b643e592c609721eec0970d2d0eae1f888ea86971f445b38634866b2ec45f2432ba04a405404d894b065312047d742f797ce0f9419e841a85c320dc2cd428b898e12e451b422d84ce09941d7422186b223ec221415597ba05542598146813f2f845f585d703760fb42bb80e50476027c479405587da08ec0178786800f001c5ee80550cce19b448d87e2800f001c5f041e1979629c2003c0550cce19b4003813917cd067e5f38a4717d22d945878a59135e07820a1c4c714de1112039c6ed0de61bc2003c66d0cce19a433086570bfe17dc303800700aa050c110807316662d2c5f48be517be04445438beb0616067c2a38be2833f175c2f38a6f033e0f3c480805b03620d8a110c00717be2fa43e88be2833f0ca412586828287199c02a866d098e179a09cca47065104ce056828a82230fc443d862081d320ac42440c18dea02a680a846c80e719b4333805500e6291c1944087833e2f8a039c07317d22d9c5f14073800e2f7c3348be500e622445f14073800e015430385f70cd2199c3368bdf00e6021c054841514a20ca2054c3f10c41021e5f2882b17c501ce22c8505161e2fa2037c459082501563348be5000e2f7c4e589cd0eae19b45428be280932f74063825d00c20512003c00717c501065a684d8804b113c1a7885e80472f840ec85d710ae14ec013400780e6181c2fb86090cd2199c32b86610cda008c22c80410152001c2dc85ab187220dc2bf8be916ce246c5ed804917b600945f0404997ba29d44ee87e3146e2f9c5a48a5111d2044447187c917c21ac4200828304ba025c074841906560b541a582e100de088403587af07ad0096003891b0b0e012403981d7004a050a013cbe10e1e09bc0d88900800f001c5f080a90c121e245ee400781520104011866917ca20ac03986070bee17fc3338c670cda1c5c53a8be103b2175c09c89b716922cd45f3891b17b628dc013889100aa00f4021800708a62f3a003c04117b626dc5f38b35139a2d240548be10bae0764011845900e6181c2fb85ff0cd22f94633800704ba025c074870f04de08743d7853d012204cc116405597ca26dc5f389cd03b220ac38b845911da1c543418133013226fc060870e804f2f842eb86090cd219b432a830107da297457d89e700aa02ac01380868153199c33680a917ce26dc5238328827329d42bd40a997d6010401184590cd22f9441586670cda02a45ee871714ea246c2f384e5146e2d2459a81338246290c52689cb123629d45f48b110e8a190431387790f9225341da8401026e268a091c8b5079104465f48be5150a200c079c7d111d102a6024807301e60a0c4928bdb004b02a430385f70bfe1824333866d004a04e412e8445000e131c04c8a370576294420c40f38c1201245ed813317c2008c33480730c0e17dc2ff86670cae198433680f30816101c2298139000e00f40918b9307ad03ce48d845917ca1a2c06080f3139a139419484c70d060eac22240f397d60cd45ed8be1054a031c088858f06162f6c5f081d9079e1c3c12382f701460264079801e875702bc42c4335875609b4200869a826701cc0248be100c202a430385ff0c12199c3368335124a2f6c012813904ba111400384c7026604ec04c8a3714a2048219acbe100c201cc02480a90c0e17fc3048bdb004a04e412e8445054a001c26381330276100404c88c502410126333866d00910bde5ed82410e1e0e8414dc0990241012653789c30bcd01065f08bdb0046116403986070bee17fc30486670cae319c336829b05ee0cd44db8b49139627345f3804917ce177c0ec859f0b5620dc5f488e911c61f2413684dd050628dc0d5818b0326010434143358536199c33685e68093177c0ec86070bfe182432b866105f230c419a819308a6092c0038239071a0ef41df804905e50cd605580a516550be65ec85df03b2085428f83d7077e064c2f480ab07190106020825c85ef0a6c333866d1386179a14dca7501862f6a10ac241042909362ef837b113108560d7823a83572f842ef81d917b22f845f683d68153028c054808682872f9c4db8142833f20ac448854082872f9c333866d152d04e6304802508a6021a011c6670cda008c4db8a47065103b65f58241048a1c3c1a884ea804b02a436640238cda199c33485ff0bee181c5f080250b1e161c5f381d917ca20ac039860917b6105c38a8453000e04e459a80ed082a0fc404b825d0506008c20088ed0f8a188209ccbe1124e0c9c20b8be70fc62f74063813917c21c540ec809704ba009c26b4139882a11cc35640ed97b6249c5f38a51182604e45ed80c701da097401384d6827310c45ee4025804a2f6c5f386070bee) (ReplayFast.packedGroup 6 0x7fe4e98b5116aa2fac27986490bae2efc03a88b683fb1964371414196ce2fa2098ca751756112c22283591386134c5aa8a43149a137c212806913262622091cbab14ea1dec5f383d71ef2117c79d85950a4638545f08bdf0fee0cdc72e86c7086a1b5c6ff88c11c3a20a445f8aa50ba63d1c7ae84211cb2415c133827b061609f413887351b12111473c8e65112a0b344e18e6d1526134c7418675148629c45f48ff90d423cbc5b380b310ce29045aa900d1f061094816892913f5020e1c78f3b070616547938399072e018c3f58e8f1ca2148c70a8be1013e2f7c3fb83371cba1b1c21a86d71bfe230470e8829117e2a942e98f471eba108472c81d917c61dbc82b8267175611fc2468487091e249c154824117d23fe45b3813114ea1c5c3bd8be71ef2120423786e902460c04185827d04e2362473c8e65059a39b45498e830cea29c43508f2f10ce29047c186a91f363ec47d5836506ee020c03484d70bae2c52041c61502fe0ea42f2898901060d645018320824729d45b38be103b22eac10a85e10af2175c034898517d6048c54389d3078a288c3e9842c82632f845ee80ad061624040a085d700d22fac54389d316ae28a432483f90ee5027e1cc839700c61fac3b78267071e07241cc839700c62f8c44887eb04ce2eac04f86ff050a04c20e4cbab17c6164444884e108021d8c45a8be10a8e1cd415c8be902622d9c3e8845d050a274c29685a517d603bc19d83ed06b201a42ec41318b222fa45b38b0f0fa2138423241119756272c3ab8608813f2f8c04f87d117d1027e031826707320e5c3f58bab17c616441528401010611fc2478be117ba02b40a488910e6a1dbc5f48b6716aa274c296864917d603bc5ed81b306a20e82031cbe9124e123c5f0806305262f9c0f581b5175611dc04f89c314de04445ef8be3105602cc5f586450e721ac42eb88e701ca04c45df826f0e1e1cd426b802d023d04c65ed809903fa048411d84d702d604c2088cbe313862f840da8bab105602cc4488beb0e6a191439c80ef087a0a1a04fc063054a2f841c78383124e121c23f829317ce07ac0da8bab17c620ac5b381ff07fe22443e88b0f02221cd4296809f17c2018c1c78be310562eac0ff88910e6a2d9c3e88927091e121c23f829317ce044458781eb036a11dc246836f0392163427d846d042a066c28283d7097d027e04f8a2308021b2c206409f813e13cc543818b17d603bc2a786450bae0d44048846d04de0f5c05280770542031204fc89110562d9c3e8852d17c22eac39a8b0f07fe07ac0da8927013e2c3c3e8889116ce2f840f582a51756163427d823b0336279441184010d8a18b204fc19b04a2273c148823113ca2f7415083a90dba29d41da809e897f116425d41ff97c62d9c4158927091e121c23f8be1071e018c1498be703d606d45d58477091a2f7c2e5836f0392163427d84f108da08542f4819b16ae2fac1eb806914522e0c3248b7d08920ed40ff8445052216f44c78993132a02942fb8bdd069a248445983f10cfa225417441ff8b962f7c5f18b671056018c5f0838f124e123c243847f05262f9c0f581b5175611dc24681ff031613cc2c684fb08da08542f48b5707ae01a4324875f088907265f081b503d60dbc5b3882b054a2eac0c584d911c606344bc8ae515d22b9c0e48a29080207fc25f88b50dbe22cc1da867d132a22543ea44bf97ba19e405683d7121e11143248b5683932f840da81eb09b20dbc5b3818b11c625e4575882b175603a40e48be1036a2eac4e7819a83932e0c55a8bdd14ea1d2426981ff0f0207243a2436f89e62a1c26c41ff96ce0a945f081eb036a238c03f818d09b22a1c4bc8ae915d607fc5438b6710562eac1ac8abd088e03a41d783d7080212fc36f867883ff07fc2bc823b040216820ffc8e316ce20ac4c58411132a0ea4034834d0faa16c411e8a4905ca07fc1b744d997c22fac32285d7177e029426c84448b973e34493848708fe2f841c7838300c60a4c5f384811ef23cec2ca8e510a4638545ef87f7066e39743638f271bfe230470e8829117e171436b847d0dce2f8c5b3882b03d62eac246830105f60c3418582f50e6a3a3c5ee8d89112a2a9453a82cd0ba62a4c7a3838b1eba29c42378f2f1f323d0c7d78aa110120ddc1bf85cb09f613c481690570f61172e0c588e30bfe18f4309861b0b62193c5f5863d17c2175c5dd860708a2113416a850b0b961702303c201088a181c26b45ff97ce2f842ff85d70b4208042d585b709ae181c55345ffa0ae40b42ff464f97ba29d454383c9177225e22d8c18102fa2922183cbab08022dca149cbab136e291c2698bdd015a0c2c5f181b5175620ac356828680c72eac1cc838f17c211fc243848f124e1bfc055864b0d56052445e806300d22f6c348830717ce2f8c4158b6b0c9e1ab45f08bdd06161dec44f8547028616c428e8a1b035e2b2414985790bed1ab6324863d14a918ce321863312e51aae5d58a750ef62f9c3488bda8d370f5c22346838ae229ca33ec42d09ce0ed233ccbdd015a25c2336cbe104961502330cf99154217fa2d1c5991872168a32bcbe9150e2d9c3bf44cf93a62d445f584f3099d13264e98b5117d613cc26443cf879e2f9a2e4ca870b9117fe7fc85fe8cab020c3f2460997ca224441586528c0f01a43af45ff9f1a1acc4048af28bef)) (q (ReplayFast.packedGroup 6 0x19da247c59704f103ce0798be8891b12047d5448797ca1fac16740e1914a038223fc7f10ea905de00e801905522f744cd817688ef2f7c3ab862888bf175c27685a088bb1914190435f96360d7a217ca7517a5103e1c189fe879b01a43d7429b97b60e8414d826e8593198c164435f94fe0022179cbe10bae223a164c4b70bd90956032884283ef22ec45841918e161c9430c418384d209ac1c64017803a005c45389b706be064a087cbe7021e04641d289b10ca1037e094811902ae2bc45ee404189da2fac12a84fb0c1e13e400382c909e62fa45b284ed17d6037c4db8bab148e239413b84fb09f201045ad8183018e143c2f38bdd14d62f8c5d5871708ce2c2c0fb418397d22d944db860f0c1a060c34881910d25060e0c180df136e291c27d84f904ba079448d8843147621445f042c9941e2f9212acbdf133e2f8a0fbc8950c4906461f883cc8307037c5d589270c09037e5f488e509e62d942768beb04ee13ec30784f90c1a001c3bb89b70306037c49386ff050a0c4c13687c717be157c2198191174e2e843498be911ca2d9413b83f1012e141c5f182e714ae1f240fb40df936e246c06f41f7911a19020c8cb6501562d6c179864b17062df41f88be305ce141c446853083132af455a84108307060c141850d09f613e43bb860f0c1a1a4a0c1c2830a1a26dc5f48b6507e2025c1e641638322060c2fe40df81be13ec27c877717d213b45f5860f0c1a001c0b18bdf0abe1174380849b0a0e0fc4055864a82c7267c5f140df89f613e43bb8be911ca2d94307860d09e6001c4db81f7093a126c3808be911ca2d942768beb09e6062412a849b0e022fa44728b65031213b45f5816317d21c0424d88e516ca062427d84f909da2fac2798bdf01be2f8212ac95d081e2f8a0fbc45d17ca157c0fb8bdf059210bc1a2850482c72fa458786d104a9037e0f2825d0eee210c034804d093a1c045f488e501be07245ee8a7502c625041da445d8776124c5d58b08889712e424b4337866e389c17788c11bfe37f461f8e2883832fac3238b8e82c7058c0e044418f3e2fa221ec4eb17c10de61bc8b68884b2cbc5f043f595ea2fa219fc33f06d30da45e541e9801e07a206fca9d01bd07861b481e087bb2b2c5ef43bd8cd611021d5c87b07550d2e1a58be887772eac302439b964e2f821c8cb8117c10dbe4898bea842b08545f0431395121d02027c5e3009d0c3e5428be485c70dec189429389520b8a13ecaaf17b509de5888be884eb1f745f4427187362f9a12bc0d7107d094652c8be683ff2d5c6538b5083fb0fd41ee41fb813223220e4c3910f7505064de89f6826326cc46e4123895a07ea08fc01b002e2cb2088c301050d027e5f083bd07760d3c3878238810702e405e854880c7296c5ee404594861a0a018cbe1091a123c1cb839901062f8423f84871756018c133876f17c600c4140827f037606bc5f58111071e0e641cb80630fd63a3c72880311cca09cc73c8be1036a1bfc02281bb035e09fc618876f20ae099c5d5848f124e027c288877b03922f7c00d8477091e2f6c6ba81210fb22f9c2408f7907060e3c2ca8f3b1e4e38545f08257066e39747388e87154a174c7a38f5d08de0d1c5908e591cda3a0c5388f2f1e862a847c08f9b1f5e148c36484350dae11f4374848d02a2362427a902d0cea1a8443386a91f560ddc1bf87b082232dfc5f383d717d202cc222408397ca1fac3de403985ca1fe2018c06317c6099c5d58be108ee123c041854702221cd408f8039006200b4476858109ad04461cc839700c61fac5f080831756123c23b826717c604445b38be88223151c3b7846d0b02175c5f589d3139a04445ef8245084600ac01688ef11da18841f88120813f2f74185867881070e641cb80631ca2148c3f58e8f17c61dbc1338383071e16547938f3b1c2a2f8423f848d091e027c5ef8dff0fee230419b8e1d1cba20a436388bf086a2a9436b85d31e8e3d74210808308be07fc04f812315260d1a091c38f1e760e0c2ca8f2707320e5c03187eb1d1e39442918e1517c2027c5ef87f7066e397436384350dae37fc4608e1d105222fc55285d31e8e3d74210808308be2eac4938a750ef63de423786e917c6099c3b79057091a0e2c5388f2f1e862a847c08f9b1f5e048c324864504ee399473c86750d42219c3548fab06ee0dfc0a08b55138640b47c681fc82472eac4938383071e29d43bd8f790b2a3cec7938399072e018c3f58e8f17c2027c5ef87f71c2a37fc4608e1d10520e2c5388f2f1e862a847c08487091a11fc3b78be31ca2020c133871702462f9c1eb81d917d22d9c09882751cca19d41cc839700c62f8c5f48b67124e121c246847f071e0e0c793876f1ca21fac747809f01062eac1338717024629d43bd8be707ae3de422f8f3b0b2a148c70a8be117be1fdc19b8e5d0d8e10d436b8dff1182387441488bf154a174c7a38f5d0842415c73c82890d420294433826f154640b42378f9b1f5e1aa47d583770dd23fe41b28be913f61ec4806835111fe111a0ffcbdd1b1602b418582cd02922a4c1c58a711e5e3d0c55089f10dd207fc5f081d9175626dc35688b1166e13cc5f585d7177e01d414441ff83fe2d9c5f441ff97c22f7405681490616117c0ec8bab1ef23e047cd8faf03fe2f9c5ee830b20ae270c7c6830f10120ddc1bf902d0f61) (ReplayFast.packedGroup 6 0xb141618be109422f6c0028117016a033c014859d0a1e02dc00080d30a1a415c37080e320162eac7db831f1b120b3435e82ef00162c8472f86c71c2a2f748168be90a0613cc7c68ff9057e0acc219860917ce3de42408211037a02fc79385e70832246c2008d7514a212945ef8dff152606643fb8bb70b6e396c2548a53069217142e984db03561aac0cb84ba84232fa45d580010b3a20dc2f384190422273448d835f050e1d7c5f18be9116621cc3a2862712f2251c2dd419781ce367208bc5790bbe1042002cbdb0dc2038c5d58be1063e2f748168f8d058a0b0c1598069032e0c7c5ee86dd0dbe2f6c06980b5019e143482b86e101c6402c5d58fb71b120b3435e82ef00162c8472f86c71c2a2f848168be90a0613cc7c68ff9058a0b0c0de80810a1e00a400084330c122f9c7bc84811aea02fc79385e70b2a10042528dff1526396c2548a53069217142e984db0daa11f437386ed0b1a3cec4bf8457022e2bac5788004832f225c3648317032e106448d8224879f2eac15285450802276441a84c8844b24fc4c5419797563c9c217891b17ce12040cb40059cca001205fc1bd044a2f9c2538001086602fc5d583ab094a0f3c2008732844b2f7c20b82251401005e052801689432eac5f480b509e61924301858717c50c1e2ef837b13fd04265d5854502120c1a18fc0cb17b508ae115878b063d0f463cc8bdc86830f5c1a083d0822317c42fe80af022102d65f0891b094202d45f38a47136e28ea05ac4a1016a246c5f18be917be1f444488b0f1756149c2728a3708ee251c36585ce816b02d45f482f916ce2f8a17ccbe317560bfc5f48a871056109c37082c51756229415982f90f2112863df80b4884f192431e8b56847b06bc120823c816b1b847c68be9058a0b0c15f82b3205a2f6c06b80cb01c60d1c5ee8bab1236149c30285e7083213945f38a51090202d42b2893f0de102d679381970b3216840cc888107561d5c4858433054a128428781bd052202d411d846d0ec212ea0ccc8370d7a0bbc00586e101c62fac0658bdd1642397c36380d7175618145f3848108323de427285e717d2149c2ca8a871f6e3cec7c68ff9058a0b0c1598bdf1526396c52985c50dae11f437386ed0b1a2cd45a68199084e2fa449e8935134614143e48be2884f262403486df1216109c5f14197868e1af4177800b17d62c8472f86c7175618147bc84e50832179c2ca8be9150e3edc79d8ff90af213dc4c5893b126a065c5f48a870a922f8a0cbca931cb6294c2e286d708fa1b9c376858d10de2cd40cb458da0ae12a42c646f18af2262a27bc54512461b7c3b941b5836a13dc100823a8a0f2a1c5f183ff16ce1df210fc6dd0a0d02560478095043d178e2f18be08dc705744c545d58baa0e3c2cc45e38bc60c5a370cbdb01962f7406b89b48db72f8c415852c8d9f0d2440985c509b51b36124881b17bd1b260348579062d18de3138c850c6d1b0e3e888148cb313cc4ef8bab13861962355ce510e451a5641b877e8c2f185c5ee4427884e12f2344cf5d15f117d625a89a6817b19242fa4029817a00a412e45ad945a2ada2b0ca2d0b5a0b6a27ecbe107ae11b402d85dd0496108a21ec5790b4110c6125843c80bf2f84122805e8833246c21840058d1e394433a834710160e2c5f181a7067e22bc16d800516590b8e1bd8be10bbe0b8c4998bde87930c0417d869483a7252c497837f0d9d06962b085630ad2232a0d1c1a3034906660cc81d317c10d6e5768978841f2f9c04c8418808709bc3878043041d078e648895883a7078c00389b717ce2cd45a48b3d169a08b404989bb0d561c245ee886b10e62fa407180d30a1a168427e891b0af2074c53a835b02fa0604344435b97ba0d6c13c86dd02ce26121adcbe302261f3c45681a5834a14b20ccc837033226ec0038be106b62cd45a48b3d04590d6e1ad886b10e61c245a48b35169a2cf415980e301ae246c31e8beb17ba2fa45f18ca914ea0f2451b8a4d0d8606f42578a9f0f022ee2361cbe9150e2d9c1af8a75050e02bc3af81590c3a1b7c3bf878b0bfe10021adcb3516922cf4355419997c227342dc8b35106e2d24282819909ba100409a8957143a2f8c45c835b12b604dc3d086c310e626ec0b346c3966a2d2459e86aa82cf05fc2f8816704f11ab63f98bea8d5708b44f446838fa211da33ec2dd05a519e64e589cd17ca1d5c2034677800e117a335c91f1541196639c8bea8ca327344e587568c9f3994736464b915e000a323cb7917c9190649383830fc5186e80a86f51785186670a83371642397c45f460d990e18b2304c9b70e6d080e4c08203131101565f08beb0376175c5e380a5153a01520f9cbe103e601841cd460789ba28da2ffc74515ed17de3c787950f7117b63658b7a8bc32a1c0cd400385b6000c516826e8ba303fc26e847e81d703ac07384148b970e342cc428981a600fc0f4423d97c208ec608823c80eb2f9413389650ca5014e0298075051116f63fe87ab165916961a8844f0885165e41b85790b4116361a487c28b030f9c5a8455f8dfa2d9c0ff414580b605120ebc39903ad152658780f28a6313142e8451187e20ba2283c995076913ae816845f0f61137e4db8b2489b3402c55d900c89a7291c43644bf8d861b6c17544ad873e0b8c5ef44a99cca20b2195cf811f361bac37686f30656))))) (q (q (q (ReplayFast.packedGroup 6 0x3d0c46b45738d0a2f7a0f2c5b903c915662168bf71632262a2aac92b128e28ea060cac315aa407c80580c089b3402c80684d9158a262a25ec6a90b6905de24d817685fb2f7405682fd14da235213ec42d09ce262a08ecbe9097a1f2455f863480f72f6c025827d00f604722a6c30105f61d8a2a0cbab085d146e7c688088a3318e428d45078d4215cc3f085ac891b3de45f386a9091910a62ca8f3b1e4e174c7a38f5d08423e343528f2f1e862a845338bb10ce62f9212fcbe311de097a0efcbe916ce2a1c32b827919221fa20e7ca890d6a073c3f640118022077c35f88e30852249c1c789ad17c6199c5378837087a23ec4728b771316141c4c7893b0f4609e454387e888532f8c5bb88e5022d00464718be316ee005400888e50d7e045c33384288a0f1b8c4c044f783e20fb20b6d01d203e2c040b680e717be1fdc5f042958f420a5226dc91b13960c4a266cbe30d0e188444a833a89172f7406583a10915025e1cb86ff0eee025c34944bf8b2e189a25dc60d0c5d12c65678ad3131512160ec845e80433fe47ff86c117621a7200eca75090900660ec8021003a00642eb80268957199c58644a9968a32bc46f44a197d6259c43a447b8cde234222bcbe90f921d32224c1fd0a1903fe5ef810701fe2c3c3658476888f0d74339830488672f7425c8146882704ac4ea43f597c2019c44b43eb936225a211ac235062d0f3e58d88b51752188a1e3c09b0c350d562e68bb4845f2f9c117405d82a201740a641e984ba0e3401e81e8868313cc5f48a8717650afe1f589b7057e111a0f2c1e50b390cfe45f8aa4847b2f840ea823c867322445558bde863f282450242f994ea07e2175c4c714ea230a0c8c9cd0321086e2eb896706aa1552015c02b005e086a161c00317b6032c53a8bdc857f113c5f342bb847a2f82159c649138106fe0df8be881d32a1c07442ad8da61b5448f8f46832f0d1c2ed8a93032d08965f3833904490a462ef85ca850f0d1c2ac42378376178a0a7c88d0b8d028e0a780a3029908ae5f081bb12050896010801b17162f9a108cbe911c22ba40cc41e383c616ca0edce6504ca394474788fc835b387441441a7954a099474741998c6e2fa20cbc38b14e2099474741798c1e415a0bbc0310eb905d65b3864517d62a1c213417388da1e1c11d411b8042006c1a04117933a2fa2088c2b9085904265f389ad099902d62ad80b481f739c474340cfa03a407c1468a9b031e1a1a05fcf3b0b2a2aa205ac66b095502562bf802681032fa43a783f4800b12c42268446800702d45f3808100062fa404a8bab150e001447a88f1058a0afc05f8ac3157a2bac2528bdb01a6033c07d8be917561d5c2a28923097e0ffc13c40fb81fe20d44e6810916b62d3c38383e71605039e4e885bc817f02045f48a87000602fc1a58be2817f2c3c5f440b597562f4a04ac0d717b502163ab87d680e70f8c34d40038006032c5ed404797be091402385188007000c06b8bda8007000c5ed40299e4e174c014400397ba2eac05a8d89059a2a4c0408bdd1cca394433a8be3205a385419b800b17c22f7c3fb8dff118238744148e5f0d8e396c529882d06920dac37080e320162eac7db800511e22fa42818f8d1ff20b0c24080bf010a113c22987150b7e000c20b8541034e3c9c79d88131e5e2f4c2ca86d71e8608dc7bc8d7508fa2a84237854d0dce3e64039408597562f4c370848101022fa45438be316ce2eac41584271ca240b470a833700162f845ef87f71bfe230470e88291cbe1b1c6c482cd1526396c5298bdd1cca20b41a4836b01c6402c06780d31f6e0014478835f0a060d647c68ff905860ab47bc891b114a35d422180af010a3c9c2e980e717ba1d14115809481cf25e43bc87cf0f922bc4485833f0dbe298c1da90570a1a0be205fcbab08322f7205acbe712361152039c86700e50256459861c810b06a4471870c81032fac0718bda800b00145f580e317b501ee2538be714a226dc51c4005800a035c5ed406d9ef23e3479385951e5e3d747a1846f0cc101ae04a8085052100a67fc8f3b0b2a3d1c36b8688800b2f8418f8d89059a2f7481680b50dc22fa416282c3057e0acc15684a117b6034c06780e30a1a001408b8029054a01fc0408317047602fc03d83ab054a2eac03584a713ae11ec5f38925117501ae03f807b010211b418b811117d227641528bab17ba13cc035807f00f62f842c283cf124a1fc436c850680d71674493837b0c82139415d890b00d626241f589cb0eae01b41758179009a046c0ba816b02e627b40bb81db147902fe5d58fb70d7a0bbc0058b211cbe1b1c5f08f8d1ff23c9c2f38595085e246c1f5840117ce3de423f848117be2a4c38a8e5b0952294c1a485c50ba61b5423e86e70dda163479d83c7032d00a65f08bdb000a045c05a80cf063e2f745f482c50586143c01480010b3a02fc07f892501ce27fc5ef87570db2141a073c2c505862f842508bdb000a045c05a80cf005216745d580bf124a28dc528831f17ba040c07f8b290a1e02dc3708be91ff23e348168d891f6e034c28680e320162f9c7bc848101ce104c07d81ad0976114c22782cd05663c9c440819914ca19b20cbc3cb0891039e82b82cd0d7a0bbc0058b211cbe1b1c70a8be10a060eac0738d751ca22f7c6ff8a931b3a22fc3fb85b909521c8c79386ce817f) (q (ReplayFast.packedGroup 6 0x6dc32b8910840320dc22f412d8bae13b43298201025a2f7c4488b0f0fa219b407f81bb052a2c3c1f0429581b620ac4db87d1161e23945bb899f0c3e14142bb86fd0d32128a096c65311ca175c2078485106e13b42d1892704022ddc4db874f025a1bf4523829487c318ec5bb84ed0bae26c413883e1150e1dfa1f0c8e516ee0f8433d8910825b04b452388768cf70d64251876b074a09e41d4867a8403194c370806904011b865ef8891161e1f4407f86b191ee1022329cbe716ce20ac03489ab04022f7c358889116862d7c329420189da175c5ed84850b46076436083970402135a358cbdf11222c3c3e8866d12f207743ea420197b6126c1008209040a1ac41ca46d989461d1a36acb7711ca1e8452389ad0f3a1e8c41e40dd871e0372369c245036d1b3e4bc81dd0fa91b061cc8720851f0a3c5ac40b58d4202d235fcbab080228d235ec50d0dfe1c820c7c18f109d115e5f48a8b08ad17362e68bdc8d6b0bec16c82c304ca0b4a0d1c91b0775021655888e111b6068c042463789361ddc1c78a948227044c31b46ab9c3a17d2211c069037a108a354c5790bbe262a352c0690492135a311ce650c451a761a3888315050046008818a8347068c3c082788d3720ac5d58be90bc205d400b469597560c1c5f48bdf0bc21fbc200444981921122348c7810d291a3e4158bab01650d2654183488d131ddc348850c823f39b408f468590ba25ea341c38f0979158655085608cb724ec50f898a8a632fa44728afe86933994736865b0691047e4fa811f0a61193e732864e8cfb3cbc23746758dbe0e72311ca830c4519b60ad813d0c5919ae6c587711b1111be2a8846e8cc32fa458783ff0cad193e72887ad0c9d196e7288a808c9f14c408f89f486572f9c7bc832a89d71ba47d786ed129613aa320c7cf12f1161e1d18a4a85432a1c2c340c5814a0a8402980c48c7b161c5aa89cd0df918e6545874a8233044c08c86378256077a317c5b31c2a3872315c9b716b5188e7368530878f3e643748faf0dda252c1e346218fb20782246c6a9091a3ec41bb8365078d186e7478be117be1fdc1788a830c9e14c228ec4c714ea29bc482851c897b177c2d1425b84da200447c825a86271b4425d410d8cb619f2083cbe9021a041c2008312891b12f424643e987d2269230cc39f03922f7a2b2c4f3150e22a42b243098c860c22306c8db0df518160fa8be082a3199c0a8446f95c211bc48f8f428c070a2412e402f97c207bc449802f1355054637f84ca828b2f740a88144839b2b040e6446196a2099c3c442cd859a118470a8286846b08d45f045319ca214c47328a808c032fa44708a3c886310c45f0423397c2019c18182328beb20a444181d48ba712d400d834f00e510c6229844f086115ce5358a43147d15c62b8846716ad093e387826f049e15ca2e8c245048217d2046c417011a06a22e5c71d164516f65f0824b12010fd65f0830307e9169e5ef8b0f0b4d16ee3158bde8b5b144c45f419580d224520c3c187032a28322d3c6cb0c19163e4728a4712bd148e52185588453131c25c85e6844f175c5ae42239056001c5d8855e842f2e9c1138223042e08a423380e883ab07542308e1515dd0346068850c867f148c19f44e789ea144c36388bf0b790aae429818f032a216c5fb84e70555079e2d981e688df3d7c23745619ebe27c2210cf5f08410ab640982ac8aa3204c7a445498ba60ab21a4ce85069114c67428a70866f0cdc72e4519866e397a005c33700150bbe1778e5c8a270bbc72f44f585de002a24ec68f0ce90d1e3478e5a859b0d1c2d3421b868e1af20eac2cd0b4d06d60da8be0812f0f8c04b40138026086a021c1d500850da61b486aa80ab02ac02a449386d21c8a23dc51917d5104e1c7847a857f270c15f417787c605da00bc9c3002d0e2e2a88bda86130c24298437d96ea1f4a18cc54917d101d6132807485130df4144410382061742099c6490265006600c8be082370d3c08d431392320c4a151c11308250a6674783470d7a0bbc590858f06322a9427a8560833729d4001407b80f603861a3860480f70e2c03d8383093a385419b8be10cde035c73285ad1ca2066c4538493175626dc5148a2f17ce038423d8861096e2f746c482cd164216ec72c86011cda3a0c73c8e7b0fc20a8c14c885d0a261cb45a0857918ca1d245f5419b870619bc2da81ef17562fa45b3819b0e7e132c5ef8beb0fa22c3c2a483ff115624b449c87df077916d627987050f4e2faa1c5c5cb16420d1a03dc347164201ec70a83370b1e35d427a85b480f7385419b860317560d1c5908e5f0b1e2fa4302891b14ea106417c87e3000625444a789cb0c1a22fc300838b05b201ec1d58a928c1b2f7c44886828c0b385419b8b210b1e3a3c30c85bc8c07180c1a38b208c073a4470a83370b1e397c18c88bf154913d670a8be117ba362c0ab84f48bc729d400145db9c3a047c41445cf9c2a0cdc178858f1d1e0c642dd8aa48b9b12e43a945cb9d22385419b858f1cbe0c6445f8aa48b8f2eb418345bf90620f7c56d433f8d8e0cfa2decaa506310cfe19f83188b77397c45f45b58716158430045b3859a1af22b0ce5f1cb6294a08fc8af023e27442b045ad80161b1c7288e5c8b1f002c72f86c68b1b2f746c5815703cd12ee25d8bde8b0b0e7c2c74427884e19145b7457f9e76) (ReplayFast.packedGroup 6 0xbbc1328e8f1c2a3874058833f0b2a1b5c23e8be717d6140c80588bf034e09a4135902d04ce0e8c0f2827f0b7236240cb8b0f052a08445ba8b7105b603543fb8e15053103565838ae106562a847a18f310d4203541e788fb0d523994216824b1501065e7fc85951ef22fac281900b1ca209947478dff032e2c1c570832b15423d0c7988e6503a10db67938a1115c20cac5508f431e5e065c587821105b6076a12dcbdf1bfa2244587821106da362433580c90be63c9c3f78a1115c20af4400825b10820e521b6c6dd17d62c3c10882db04ce0a545b88b751c2a0a1c7fc8f79043639441778e1d01620cfc2ca86d708fa2f9c281900b0c9e2c1c570832b15423d0c79886a1057a0f3c73284d486532c3c1088801072a096a15ecff91f1a120454c424b8f2e15f206acff91f1a12047cc84ea815301a400480010dba1b7c63b814f0a822f9c5f5826904d6099c5ed80d50012000436e86df18ee38540a785411ef2086c72882ef04ca3a3c70e80b1067e3cec2ca86d708fa2fac45f81a704d209ac81687f70b0e3c9c5088ae104961dbc170866117ce3c9c7fc85951ef22fac281900b1e7639441328dff032e3cbc7a18aa11f023e6c19486eb06ca1bcc7938ff90b2a2fac36e8f3b150e195c10886dd05b62f6c06f8f7917ce402c5f58e151d1e35d45d5868f1f1a146c24081771cca0ddc6c4809b06da0af405440d597be22443e88b0f04961dbc5b383ef0b3214b408b878108b2238413c843b009a24dc49586a906b20f9406a803284972fac132826702fb246c5b3849282a32eac33c85e6829f000436e800904d6310c13381bb09da175c0a7860503b22a745ef88910fa21ab45438b0f0b762d9c3c0852d0e76070c55888e104f1053e2eb81bb0012000463b86df0dba09a41358c4304ce01a4265845f02a20fb41cd8239060209ec125814f17ce0ee4153818102fa0ba44488bdf0e1e18444da85a4877320dc32b424b906e249c2768c4304ce24445b38bab05f21bf42a286d90f9216c20a7c9b7138d02c658f82cc803f166450984f3042100065ed80c300122f6c034801f00022fac5ef87d1112209942e6867f098e246c07f8bab020e1394270826c8003007c5ef8bdd06160024135826500d213dc1f68a9d0002101a00fc01f01622f740ec8069073502c63478bea803f3cec0048d8b1aea2f6c10d858d0bea144c72888bf034e2f74135826904fe3c9c508859507723de45708be704ca3a3c19f8549119a246c3fb8c4302ae40b40348f8d0b9a19fc24086e71f323edc26384b3098a3ebc4a5837f01620f9c18581bb090a215c0a785b70b56089c125801e81632fac80585030de62eac5198e150cf237fc0cb8b9b1e5e15fc5ca88090d4e02c200fc099003d0ee65ed80690b9a19fc26389b7138d09fe064850d0b0d08d613d827f04690aae526837c853309947478d75043638744148bdb03b6188c51687e1156e15f211fc3e707ae064a0e8cd75050e2f6c5408506830f0b0c384415b81c61c2209ec15b027a145a0aecbab061d053e2eb81d9047d020634e8e6c801301a400480810dba2f6c2e6867f098e26dc4e3412d8bbe0e7c2c28bdf11ca291c0ae40f78fd21cec1d4877f097e17bc1dc4081801204b45f58bdb03a201a414c82ab12361cbc4728b7701ee1b7c22a814b0102209c5d18ba90f92115c582873b0e32061c506814f109d0aae33f84c7136e271a14cc0690a8217320e8c06903a215042e641d18532246c3978a4711ca2ddc07b86df08aa276c4dc81d10296209c5d18ba904ee1f2422b84cd0d0e0aac39d42998cfe131c4db89c682bb057409e8299060e255214cc307173a284a084ca47021100260048bdf11222c3c3e8866d025a2fac58783ff0cad03065ef88910f961b3458b87ef0c5a20042aa400997ce0f847fc84811f1a1fdc0608fb71ef204b45f58503201635d410d8bdb00d2165448d80091e760a645ed812d17d6030448d8b670dbe31dc1b8882b09250a665ee8d8b0b1a19fc0ab8ac71052131c747851317560a6451986d70cf23854816847d1bfe1b9c0f083470dda294c3798aa5160e2b847cc8faf1296026c80a90250aa6127c1ae8a7d0a7240848088fff125e146c5508f431e6239445cd449397562a1c17c835f0e2e10642ff85448013076435a80c318ee1b7c48d8b6712fe25dc004852710562eac54382f904da1c5c2ff841887c304b43478bea86e3000c384429591222c3c3e886ce8323224458786c281832eac5ed8be709360fbc0968beb00d2141401885cd0dbe1b7463b85770d820a54068857907c23cec5ed873f1d1e07643fb8d7504362f9c0bb8d891c2a38742fa851316ce3fe401884811f1a40b448d85951ef212ac41582e1150e136c1af80e10cae06443308f270e2e394410886d701be09b46ff88bf1736124c16d847d0f922a947988add172a19f437385b10f0225e428d86a71f3222544328ae715ca0ca41b88e650c7e09f41b2837706e60db406045778cc22f7a14acbdb0936076436085a309ae167427c84fb052903461c7868301a22a52282c12d0d1e2faa234c74506fa11a21f0c4f909f61a221cac96f0f3609e41f8859b162d0a56102820184120e52096c12d09da175c31d806910562d9c5d5891b0f122f7436e86df18ee0be43f189ab0a8e151437e867904020fb426b87c917be0c0412286350b62))) (q (q (ReplayFast.packedGroup 6 0x1b4c20240d59cf60a8c73c40c197ce126c03a40b5810a0022059cb0f081102a60ec8bdf16ce20ac5e38a9d050a1bf414a408590562eac2a3401797d62d5439c864901c900265ed8001001202a45ef87d1112201a42e68b6710561b7436f801701662fac5438b0f010e0ffc0bd873b010902ce448882b07da02cc59f873481672d9c4158294802f2eac0188016815301a40048001004a1a0c1c783410bbe20ac5d58b450cb205d45f385d109ad01d61d58473063101b64e4855e80671654570402580d22f6c00485cd18ee1b7c36e800116ce20ac5d580310c7a005c4db89cb139a10045f382a50f92126c0128bdb001200045d58017136e2f9c24d80690e4220ac2eb83ed09ae0c043888baf04022282012c025112215341d58757094a1d4406a402597b620ac2e68bab0062005c5178b39136e2f9c5f5821b1c2a387405885ad078a05dc6c48481138613d428986c71e761fdc82b8dff050e0d241b580330af2009409581290e9100965f58d751c2a1fdc6ff8bdb0b9a26dc5f3902d02ee36242408f7913863e3479d8025145e2eac2bc882b16ce2ce45c1804b0b720aac0ef897904be2b9455e8249103209f435488b3078500967938549142211f437381df004a01b2019d02d17d63de47c687f720ae35d45ed840f14261c7c79380df0a9228441b4847d0dce01b2012c0df06d1005e5b3882b09910026000882b175601a400b8bdf11221f4439a8009046e2fac2f085df1396273418b8757037a169c3eb4009800220ac5d5801717be224439a87d116ce01a400486df18ee0fb431e8beb01522ce41e28b831396273420087570eea18fc4598ad10556106448d85228013005c5ef800100122eac448807517d617844e589cd0eae04f42d3832f0dca0c541ff8331010d005e0008bab16ce20ac82b80690166177c01980250bbe20ac5d5817516ce06ec1ab80eb002e273407083c9026e2f6431e84010dfa073457b402597d617844158bab02ea005c4538bdb01860c1c4da8f7917ce3c9c81687f71f6e086c27a8e1509ae387438a870f0162064c01285130b5a08d436385c506e23a3c33c8aa51bfe1524143847d0c4619f415e40b380022eac4158009016a2fac05985e11396273406086df080240b408b8001016a2fac5d585e101822d9c36f84010f922a1c3868418822f106452881170756153432384a50bc6035208bcf79043613d470a8e1d0162144c36385ad1e4e17147c68be709021fdc7db90571bfe0a1c1a4802881d720ac2f0873905fd0386034823681ab082c21140c19aea086c27a8001175602d45f58e151c3a02c428986c70b5a20ac0598f8d00122f9c2408f790fee3edc82b8bdb17320d241b5902d005200044158bab00122f9c05a8beb17ba2f6c8168d750436385470e80b10b5a13d428986c70fee2e641a4836b02ae362c0598f791e763edc82b80c1026e2b5c4cc83ab0b2a37fc36b836908fa2c1c06a40c197b600040048be7094e012c4158bab016a2fac2f08bdd061640b46ba821b1c2a387405885ad09ea144c36387f717320d241b581571b1602cc79d8fb7080203841d584a50182162a070cbe71ef21fdc82b8d751bfe0da41568b0708fa165457082bc81ab2b8415e40c1840e108a05ac0010fee20ac5d58fb716ce415c10d80690376175c03a86dd0dbe31dc31e8e1513560fb411c8e1d1d1e03842a68245016237fc2e185ad205a0a1c5528623055a02a44e18b3908021f247fc80b50bae27fc493870d146d02d6214817d201902a65d587e3124e132203ac06907362f72019c9b70b5e133a00fcbe70e9e26dc44e84de801326dc5cb4001801200040ec8bdf0c0a2eac03a4001801200cc0c185df04d209ac000826717b6132c1488a1317d613cc30584f90a1a02a45f3863700021b7400480330306132c5f585df00d20004281801f05b63edc13582690522182c5ed8267142613cc28680a917ce3de41418ff90bf205e4805859d0436394417782651d1e40b44bf896d12ee25f470a84d71c3a399405880fb034e0cfc0ed82ad08fa02d45f385df18862f6411a8241136a08fa05acbdf1bfa1f4414a828716ea2dc405a889105b63de45f3828317d639446ba8bdb01921c0c1d883ad1b12105407583f11b3a0ba424e81c70d4209e4798818108de149415e8639065102d6793867d1e5e0cac15e80b5079e030454082791c52207c2718825086e290c3c640a985062ddc30c88e5025a1dfc08b87c902961a643a1897515bd00ce004800104ce1b740a78beb006618140ec8bdf161e22443e885bb16ce14b43c081c30e7609e44708a87156100ce0a78beb0436002472882ef04ca3a3c0008e151c3a02c419f88bf034e1b7c36e8f3b04d209ac816826717b601a42a08be71ef2165436b847d015213cc30581790bf213e428680d50ede1af424d87770e6200cc5ef8dfd1e4e013419c87d1161e0a1c50886290fde0ca47c684810dce193c03640d5801209ac054850d0bf205e430584f300021b7436f8c771c2a053c2a08f791aea086c72882ef04ca3a3c70e80b1067e3cec2ca86d708fa2f9c5f588bf034e40b41338bdb1f6e246c12d80011f6e02a47fc800909f205e427986dd18ee38540a785411ef2086c72882ef04ca3a3c70e80b1067e3cec2ca86d708fa2fac281900b117e069c816836d17b61fdc48d8fb71ff23de46ba821b1ca2) (ReplayFast.packedGroup 6 0x2f746c580c303f6215c0ea86231ca2144c27388bf15022a94156803308fa3e643738faf12960dfc03786a11e6240b405f8809125e0dcc010406f861622bc03c883280cb2eac0328bdb00de2f9c5ef81d917d2002404781d3004a02f40048bdf011e00c43b340bd89da0a8453a8ad3159e1042012c1d90049023e415806517d2002400382a1158201bc5438b6717b625e4471808f0cba2f9c5ef81d9037619142eb80bd108a08742d586ee811f1c5c04f406580de2f9c1f18bdf03b200243228bdb17ba019418580ad0622033425c824102aa10cc346815308a222dc285808f043901be5d5806e810f2b1455d8463082101be5ef8bdb17d223940ec8a8716ce002432285d7105618ac5608ad3159e1a040cc88e30f9220dc10e824101b617045dd84f109de150c0fb817905061b7c22e84c7082101961f189a880132eac032812317d62fa4415806f00121c5c54387d116ce0c6438689790cc224b41be8463043d01be5ed8009010e2f9c2538065061e1fc45f58be9150e0eac0378be917d605c4032406f961e0b8c07986950bf601ba043c065061e1fc45f581070b3e1c4c0438be880cb2eac0688be90012048c5f5882b14ea246c38b80651056048c38b80d117d22fac003809e80cb05f45f5812314ea246c10f8be903a20d7c0a78be717be0764032809e82fb106449f80b5076903460048bdf060e2fa40e8882b02461c5c5b38beb150e2f7c0048007075e2e0c068891b083206044a482770ae1053e096812280132fa45f58a870012048c3e88b6706be25e45728ae710562eac15c86791236053a0b8cbb1000e19e42f0400997be07640918beb10562eac38b8be916ce2a1c0e8812d17ce0d7c53a891b00122fa45f58bdb02462eac5ef882b0e2e04b45f3813d123629d42ca835f1ff22d9c543811709023de421381d10a063a3c7938dff118213d417885130d8e10d43fb8f8d01a23edc3f1817d083206046ba86df0e8a3854143902d1506294c552854908fa1b9c37681710bbe07641c88007038e2cf400a84af0a3e08fc1e585250ebd05c682b85711cca188c5828f2f0cfa05c43e0817a8013087c04f8007001201941da89090831027e48d8a7506be07445438b67175620ac2f082a1078a10b41da86df08021f244bc8ae5156a2af413e406596ce2f6c003800902ee0ed44c8898f132610b419d875903be119c0b182b6802b177c0ec81af0576090411c8065013e02ac13d850d03060054148409f81d6064c0d58355013e0efc23a40d18bbe2d9c4158beb150e2eac5ed8123025a2f9c08b842703a2076405e80d10bc20a845148b83032e135c180830b05ea0c3403487110ebe0f440c98979089a1144285841c81a32f6c24d81c9000e034209eca5109361062096cbab085d048e0918bdd17d62fa45d5882b0b2205d454387d116ce136c09e859f0e9e045c48d8bab112202b4185882b17b6001c0bb8679146608a4175851d179a016c137812d0a5904f65d586790bc104b60d784e882472fac5f48bdf03462f6c4158beb17ba2f7c5f4813d040e3de47fc8a8716ce2eac08b84811b1616cc6ff81d50a261fdc0fd8a8314a613d43638e8f154a0dac0ba850303b2030c185900b1f1a246c1058bdf17b6012c2dc8a8703b2030c5ee80ad000e1124004843d024604b449c89430e2a23bc474420ba0ae1784311902d02963edc2e689a907f228a410541a3975620ac5f38609000e26dc5438b6717b6246c3c28251148e239402081a315fa00c4396420b80d21dcc10a413d9ff212046c585b31bfe07542898bdf0fee20ac0fd8a8314a613d43638e8f154a0dac5f58be90a062f6c0618f3b17ba402c7c68f270b2a152450888cd0dce081c7bc82011f323ebc1b286f3027a402c5f58be90a0612047c68bdb01863cec7478d8b0b6637fc0ea851317be1fdc5d5882b03f62a0c5298aa51e4e284427a86c706d615242ca88cd0dce3fe45ee82071ef208047cc8faf06ca1bcc00381771f6e252c04d9015204a188c79780bf101224bc7ff90112042157424f830514fa40b429c413da0ae188c79780bf205a04f2103cbab0c12001c0bb81a284033c9c79d859512c1074e1f185d5096a0e3c5e4884a8027074c2bf8808801f2fa40dd800f178e004c543835a8123024410e41fb9b16385457741db97d22a1c3ac81da83cb01a41f641db926a24ec0cc41d197460aaa0e3c5b70525070e5f48b0f0fde1fc4232411f87c612e42eb81bb062202b42de868c8163086c70e80b10afa1a7408f41a78c46052a0cbc3e3096a2f6415d851e831b2944145418b853a22da0c1c25d0a1a06340c541719b3e367406f879502e20c720c0ca6b148628da0bdcff91f1a252c04d80210dea24bc1c28809204a2a8480a855b2016155c4fc8d8882f312d40e48320829f15cc38b8bf682970ab4019847d078d04fe05d825c827b0e1440486a2826f3e347c086b3100900ce79d8b07006503ae0528453032502f624d83e30ba2091412080bd041e03aa096c2211709048e1da8987098e2ab206dc1bb17ba036c4d483fd08c101ce5f58645037608ec236853d04861c3c1a8854b00e6159c25b8122825704fc1b140f597ba0c2c5ed8145015a09bc46a812b03f60a5c14f84c501e904ae5ed8bdd028a0a6a094c7eb0f11045e4538580812b2f6c16c838b10ae0252075c5d304dd03865f581bb09ae)) (q (ReplayFast.packedGroup 6 0x4c4488bab0e6a00545e38009037619142eb8bdb122203940378bdd015a2fa45b387d100f200ac4db8bab027101e65f383ab011e07ac06381450db606cc03c408f97ba0394448808b08d601e61eb826f17a21b6a037c02b002629d40a8402b97b600ac5f3806f001201e45e4808709e6004c1f18015037619142eb808f083e152c5f483ff00ed023e5f38be9093601d2043c3e30062212a03cc01300f207d40ae4079801201bc2eb80310b3101de5f487d116ce2f9c1f180c112f2114c146406f8012004c5d8806f105619e439c406f976200ac00485d7002600545f483ab00cb0c3c0f88be90fa22d9c5f3889103761914415854d02e6114c06286da809b2f7418580ad019a0132015c01317d21f44015889101fe23dc059404d897206940a3402b802600ac2798be90fa202ca015c1d90026224400a80090bae2f6c5f487d10b8200945e2888111ed004e5d58012804f1f642b48764804b19145ee830b015a033400c8432803f0c34164401b924e168a00cc31103b2175c48885c10b6e0692009cbe91bfe23045ef81d90fee005480680090376175c4158bdb1d1e3e340138fb700260bc42898ff9004a2f6c4158009002a004c7fc8dff11820bc428980271f6e2fa45ef81d90fee40340dd85d71d1e001c82b8541003e3de42408019114e27344e58e150b9e013448d8a75083235d41438a8314a62a94816806f0b0601dc180871100ca14d45038dff1182144c5ef87f71506294c552802b09023e3400d8aa3034d00ae38780910055019670a8dff050e40347c6901d0c36052a012c025037619142eb84ed06de11ec48d835905f2149c53a806f0831009682b8541003e00647bc8481114e27344e58e150b9e00944538b6717be07640dd86450bae0d5c17f839101d600142a584f3110a25e447187c908020a0c25080ab03260f4c23a871507ae130410e85630b6e0192012c025123629d420c8d7500de0a1c5418a53154a40b403b8301061605fc311814b203a25ec29a8a0680572f7c137870f0056135a03bc8c10a2638541438a8314a62a94240900d0c8a3e3423683ed0a7a0f5c0958d8900ee14d44f58aa30c46052a03bd00d1f1a40742a5814b06a21882037cb6703b219142eb891100b60c04185806f00d21b7436f80e104da01ce37e8af680df17944c7893b126a1dac0b3405b8c8a24440dd85d703ca05cc2f282a7127624d40f6404d914e2d9c5ef81d9037619142eb835705fe0e44075854b09e6160c442897911c61f2410e84010e2a0a0c0c980ab0941006653a85e68027009c5ef80090026006448d83ba80332f9c1f3864517ba215c18581d90376175c11580190a7624041b18247027603d2009c02717b6030c0268be709023e342ca8f3b1d1e37fc4608d8b03aa144c5ef87f703f62a0c5298aa509ea1b1c1b586d71ef211f4373905717ba3edc6ba902d17ce12047bc81571c2a07840198e511f322e6c7d78f31002501364db8a96804f37fc46084f517be07643fb8015201a00242eb8bdb1d1e3e340188ff9004e0bc428986c7205a01bc79d8595010e2f6c004801517be009c0ec86451056198c32e847909061244244854117ce023c5148a23145e047c02d858300e60c0439a871100f2013403b86ae809b2fa45ef81d90012175c4158bdb0e1e135c476841d0056012c02685b104de078c15483a880e7076432285d70a7a0bcc12385eb014a01ca02dc1d90bae17042d5805a811f009c2a08be70912120c32e8bdf03b2005400485d710561ce42e085ab00b5021e2a0840f0b3222845db84cb17ce3de47938bc90b6e415c24083e3093605dc21a884b10c2362436b84b700ca11f470a80fd0dce2bbc2388a8314a62a941008f99026e02fc30d8f2e80f30d4415f406f978e19141ab82ff09e205e202dc1d9037619142eb811f0dde111405780a500aa03b4180819509ad009e0188be917be0764004882b17b62f740378bdb17ba033418584b912d602b400485cd00b62f7c0ec86450bae27bc1a8802680df05dc1a084cb08062f9a032c1d90e4e25cc17940159756005418787ef11222fa43e8806501fe2a1c5b38009080203a4560897880cb2fa400a800917560764415830f0fde1fc403286770a9a0834179406588021782010cad3159e260200ac065175620ac037871700422f7c5f48a8716ce00240e8807917b620ac004806500de2eac38b8bdf17d204b45f38a8716ce045c010835f14ea106448d80b50e8a1de404385d703b20e4432284d1038e00541e0851e810f0a845698acf131901e60128a750832246c0438779076901be5ed80c30012175c5ee830b17562f7c0ec8be9150e2d9c41581a3022e246c05686450456008c29f8069054e050c1da8113075100865d5882b00421c5c5f4800705422e0c54383c5001207440378be9001201945d5800705422b3c2f089cd205a07447478dff118220ac01082f10a2622fc5528e150e2e139c3048be709022b045c188a71ef2399454383c520ae3edc5ef81d90fee140c5b38bdb1f1a27e428a8d891ff225e457788e30f9e1f2431184dd055a060423e84670dce2c14376821115e235d42ab8f3108de3e647d7817b1e4e16e43c1821d04920ac2037ca75123610b4258402180ca2eac4158be9000e18245f38481001217844538f791cca415c7db8dff11822f7c3fb81bb0c8a175c5ed8e8f1f1a) (ReplayFast.packedGroup 6 0x402c2798f2703a20114004800317562fac415800709522f6c5f48f271cca13cc5b3811702ea024c17d8f7920ae37fc46084f517be1fdc0f785df0586104c7db902d009200245ed800717d61a6c16185df1756000c41584a917d217842798b67022e024c17d8bdf05b207bc16086650cbe160c0358043069e113c15f8005076e0f2c2f4843903d225cc05b822501f20dd2024c7091676394413082ef03d20e3436380bb176e167446780050b6e362444d81d501f639642e28e6d1342152423e82bd0cfa22245408e1515dd011653a809f05e2246c1298259111a22cc28985ad043e40b41fb86c70b8a385402288c10b5a39942408f8d0cde3edc14383491506052c736808e808b02d41da800f06761264174402997b6002404982fb17562f7c415800309e607bc5ee80ad17d22d9c0ba81170caa00a4064841704ba1c5405d844280532fac0038bdf17b62fa46ff88c11b1607542d6882b09ea144c36380c317ba12a47bc90570fee12047c68f27011205dc2e28fb7205a00a41a488d8800f000c30784f909f6001c5ef800917b6143c384402f8012000c27c84fb0a1e0994633870917be267a016c0930a1e0bec5ee8145009202b4536806107ae0404085848b0886267c490400f97d21cec32083a8800700245f4800311221f445b3800f0bae00b417d81bb0c8a039436d8055005e062a016c00f0bae2eac5f4800300b600240f78a87005a2fa40078a8700122f6c2eb8b671056000c3e8889100b607bc132815b08be224c41b869110460c4a016c2a115820d2c41b85a0801f2eac5f4800300b62fac05a802d17d6000c02f800317d2016c1ff800f10562eac0ba800904ca0f9c3098beb150e02d45b387d111222c3c48d81d10cae040c4bc83430da22b940318161097611dc3f7881d139a1afc10b804480bf267c5f3402d8542178400dc9cb139a1d5c5438b6710562c3c08e810304d9003e02d8009001e0e0c3d3805b00122f6c0078383175620ac0f78be90aca006c5f383db11462f741de84c700060e7c44882e10c4a15d41b3834b16ce2fac05a842b06be2af439683d1130621cc0b7401b8012016c00783830f4e016c0048bdb01ae003c1c1844b092e131c5f4800306ce07bc2b282e10696102c5b387d111222fac05a83ff02be071443985f0801f2fa400187d111222c3c00d80ff005a000c5f48bdb001220ac44887d116ce14b402f81bb0c8a0bec06b805b03de104c04384c7001e1e9c0f28927073217943f5898f132a0d32016c6b117cd006e02f85d700122f6c06b8be900062c3c02d82d900e6126c1d5801b0fb606ec01684050062134c1ff834100ed01ce5f48003161e1f44448805b17ce10241a080b5124e11fc47b405f97d600b60048bdb0006267c5f38be9150e035c5b3882b00b6021c48d8a15052900ae41b85a0800720ac0018beb00122f7c02d8be903de246c5d5802b17b60b6407182fb02ea2f1c17f80ef037624440ad835906a21fac2a081e514ea1764141803d17ce265409e802d00062fac5ef805b00621d9a016c2f900e6049446981b7005a089a015cbab1056000c5f58bdf00b62fa400481ef17ba0c0c5ed82d9158e05d45e380ef1222098c13087eb06a2012401e8a5f0741000e0048bdf00b600ac0018a7500be016c004826304c2218a02fc37117b5000e5d5882b0056016c5ef891b1bfe230427a800917d207bc7c68f2703a205d40319057054217842548e651706229c5f38f790902017c53a809f05e2000c10f825304b222cc28985ad205a0fdc36385c51ca2396473689a117b604f403c805b17d200240f7817700620b8405a817f0cad01e67db8419005202d42eb80950121017e004805b03de017c13182610521018e004826500bf002402d818717b500ae5ef8be910562eac0ba8a8716ce2f7402d891b00122f6c06580c30e1226ec11685e10952229c5f3802b098e0a2c05a83b503121de2015cbdd060602b406581550e1200ac0a48063088a10fc0a987eb08a2142c05c872c80b72fa40048b670cde0b0415a867303de017c5f582ff123601e453a805b083101e63c48bdc80e72d9c039854480bf00245f481d10cd22d9c415867303de0a842f08a8716fa2e0c4e689cb00be1f4458781c30c6a04745728ab5157a09b426e87750b4e11fc36581910d4a072c2ef827c80bf2f6c004866f0cd220ac2548be709022fa433982a117063de4732850303a23edc82b82c1056a3fe40f78f8d17be37fc3fb88c109ea246c178902d0a2616b436380a3001219bc48d8bdf17b619a45f486730bc2229c1508b8316fa192441584a917ce074432f8665056a07bc2ef80c314ea060402f8215086201e428f807d0326094c45983c1015e056430e8b131032195a051c089013e29d420c818104a60fdc70a828706922a0c1b58e6d011e052c805878903ca02460ed84b0811f0a1c73288891ca22a02044c009058a19a433985e1114e0ad441584a917ce0b04150891b17062df432481d1055e2f7417e8013028a02b409980890646131c145826f04421a2c5288a430ab2248444688550a2101e6004866917d220ac2548be717b6024c33985e1114e0a845c18a8703a22d9c162857108d209dc4bc845911c614dc39e81e880df1b144ad402b8bba0c2200ac4c300ce028a009cbdd138a06341c54009905600240098bab002a19e439c40159056)))) (q (q (ReplayFast.packedGroup 6 0x2f7c00488910fa20eac2a689c912de08ec2368b55002e006c3248911013a128c137861f00b211641f1841a801f008c00080030cce20ac3388b6703fe2a1c5f584f3004a003a014c23b04120814093400f804600040018667105619c45b381ff150e2fac279865d0cc62f7c44887d101fe01b45aa8649009a2442004cbdf10561644111400180061a3c000800317d613b44158658800300245ee802300520004007868311ca000c0988b7703b229ec47d89b1170e2a1c18f80f7043e17bc220400f8052008c341802917d61d9c000800300122f740148beb03b2175c01588e5124e1ecc01781310dbe003c33a402f805e0d64077402f800623940ec8beb0bae00ac0dd8b7700861dac2a7400f8dfa06fa000c02900461a0c022802903b200245ee800311f601240018045170e0024493800f000600245ee8a7b008a249c47d8b6717ce00a40ec802300021dbc0178773076a165c21e898f0f6e059c18081b5012d003e1508ba100062f7453d88fb170e02d45ee821f06be2a1c5b383b50406264419d800f0eb205fc0b188b3120d0126215802f01690116014802317d600c43b3404397ba29ec5f58019131e059c1d48301054e19145df402f94f61042014c00917ba00a4001813117be22443e880ff0dfa0122014c0290d1e000a014c02317d6175c5ef88910fa203fc0048b0f075600a44158927071e000c3068bdd14f62fac2eb8bdf005e1d5c39580b50c2a21c44398064805f000c5ee8a7b16ce2f7c3e88891016a00bc39485fd030a063a017cbdf11222c3c3e8862902c2000c53d8b6707e60f7449b85e4805324cc2cc81610151006653d89888013010c00480450012000c415865900ae010c00480031056203c5f581d9003201a41cd40198006008c0218057001220ac407801917d629ec012401980320d64011838f00ae010c00480031056203c5f58927131226542eb81d9005606ec4d888e516ee05dc13883f30ed6153a00cc0030012010c415880f01dd004e0ec8beb0bae17042db85ab06222d8400c40098006008c0218b7700ae239400481d709da02d428681fd17d613cc3f48013050a0764537802f0bbe00a448d8a130da900be47d8b77082215e450989ff08821b52009c4ed17d6249c1c78a6f076a26541d281088013000c0098057000200240ec88fb0856246c53784bd1301004e00480570ece2faa004c05b00ae008c02188e503ae07645bb8003124e0e3c0098001039e23ec004802f0dfe0e9c142869707e2017c0218013133d017e02f802b0b2e196c3b9822f13e6148202fca6f04ea14c4087802c8027008c1cb805703ae2fac2eb81bb0c760394009405b80ae2c34011405780862f7c3e8889101fe23dc024c7d10165011600189b110562ddc0428bab0991010e011817717cd00be0eb81d9061607f41f7850d01ba246c53788fb13021dcc0174041876a1b244c540378da22792017c42b087a1dbc0da86fe805b24741f983a900dd00a630c84ad09f60de2013c0270ac61f62011c0031756246c193401b97be1b443d44013861618ec0dd81d90bae172c38e80a1014e0a3c0c18036802311ac045826e801309a400840079c2a0c6c2ab8e791cf60354326885d0a11000e0048003000e004c00d8bdb17d213b4279831911ca2f9c46d88e116ce1f444bc882b09de13c41d780231582084c18088b5116607045c88093135614a42128069066604442ec4023912220ac5d583250ca21ce200dc003000e13b44158bab0e72229c27983db17ce2fa45b387b500122f7c5ed82d901c6004c2eb81ef05f606ec0498967050600f4200812514ea04f40f287c900a621e41f882e70d0e21a409785a5116e2d7402b829c8027000c00384ed10562eac39c89cb003627343ab84f307b62f9c5ee8be916ce1ed4453885709e2002427780d906062f6c0a287d11122175c0f78319161e25e447080290006001c278800909de2f7406c8303123613b44158bab0e72229c27983db17ce2fa45b387b517b60b640098022805303fc0e287d7054e06f41278900803700245ef8bdb05b2000c00384f109de2f7406c8303028a13b441584f317560f6c5f38be916ce1ed439c88a710ae175c48d801304de06c45ae80610126259a003c00717ce20ac5f58003095201045ed4007800e2fa45b3882b17d6000c2798bab003600b41d780290bc100b600481ef00862f6c0038be917d6006c17d819b075620ac00184f316ce2eac08b84fb09f2183c403810d005e0b4c016800901260bec5f4800309e607bc2ef8b3b071a2514218811500e900b653a8be91236087c14a401b97d2001c5ed83ab1056000c2798b671756045c02180b517d600240ba801b17ba0c0c0568655019607bc27c860f100e00b4169401b875e006c2f04043800e20ac5f5800309e600243398669056a0b041628bdb17d22d9c3e883ab0542178408b8693139a272c3ab80290c922f740a280ad056629b432a81bd07ae1f5c3458283027d00a64e689cb0eae2fa45b3882b11022c3c08e8400800f001c5ef882b17d6000c279800903de2eac2548bdb05b2024c0148be916ce0a8402184a70b72105c02581a9011a1c54471807f033a0e8c0d0850109fe162417b809912f20e241ec8abd156a246c37c404397d62eac0038009000620ac254802917d20a845c18b670a063fe45ef8f7920ae37fc46084f50fee) (q (ReplayFast.packedGroup 6 0x293c22c862680872fa42818a8716ce04647fc85b317be37f43008b0f03aa2bc41a58513117e2bb455280219f6e12047c685b3005210d42a48b6d0dda399470a801d2016008c4a580650cfa35d4058401d85f620844b3804e801f2fa45438b67002a2f740f780010ce6288400780d700e2104c5158a31092a2f7c10f82e5068a1804587876d091d003e00a8ca917ba003c7bc8a470039003e7db80151b1216cc0008e5105de00e45f48a8714422d9c6548b53006612047c6850302323fe40148e911e4e10d417d8bdd03de008400a8d890b66000433982cf1ca20bbc130803917d22a1c5108b6719522d4c019809309023e342818ff900523a4479384351cca0bec0f785df16760e34148859d1426003c40b83550b6e034c28783e912ce0d4c8058005113603ec552854916da1bb4011894b00ca19f44fa87ad1c2a01f2010cf3b14ea246c2ca803b0dae35d45b680070dda22fc552820100ca252c011900b03ca0082007c5b31ca20bbc2408f8d1ff200a421a8bdf1bfa0d2c0ea8bbd117e2a942a48b6d0dda008c4a580650cfa003c70a8aee808326dc546403b81be2adc3a483a9035e1b241da4015802a2fa4036803380722d9c4e1806914421722017cbdf161e10343688810802b3854065830303de00e40008e911f1a1204049808b015a39447db8337002a3cec01782d90fee1f9c1fd888b0ce6197c035826100ae402c02d8f7917d23fe45b38175150e140c08b8e65001601ec25380c9009616e41d187eb0b12165448d821b132e1b5c0d68b6d117e1eb43768aa50046252c032803313ea39e45168273007613f410c804080173cec00583371f6e12047c68f270b2a086c21a86d7035a2db445f86ed154a010a02dc9b71661010e0118201010900be000803900b6032403c900b1c2a3a445ef8be9002a01b42818ff9011600bc4cf8f78805f3944005833717be37f44608043154a00bc7db84811f1a2db43768023129601940198287059a003a02dcdfd17be000400a8f3b1c2a3944005833701163edc01c8e911e4e165414382cd086a22fc36b8aa514222fa47fc8b670fa201b4007899f150e140c3ff8f7912f2158402d8bbd2016285c1d74015815a024c065830303de177c0338015098608cc42683f500ba09bc0a6838d069e0bb423a856b0502041416840918dda3cec5838051012229e403286a112962a040b6802281231654570406996ce01a2047c2d50835022e337817680f30e04094406f8a560cec2c7405b80de1bb453b805b0045016650887ff00a1008e522802d004501462408f8d0ac201944a5837f14ee3e54498808b00b201e2011c0770046014203ccab30dee009403c830481172acc37b802506ba01e600f80791ff21fd2005c3370015022603e851880533944014406f890201ba040c00701010216032894a80fb2f842d986aa80f3409c58e4023a04a008a03bd025163901d67988550804b40b40124073919a1b9a037c4210dd1017e02f8bea805f0dac0174007800e2f82036cbe117d601ac3c440578c8a02b40f9853f00ad01ae5f08beb04c2098c0f98bc704b901a6543895280cb3e3424087c080c7310441087ea80c305045304009801239b202fc64507260e340dc84a080b7252c2408ad88023177400840598ce60cd2014c2ef0051015e12e83e901e101565f3809908a6106a028c01f088d01360288059018901265f28261058d01162d485328073000401c40439cca16b42ed80fa80732f9413289e8800300045f4400783aa220c003402b9ffe00aa017cf3b0b2a1b5a016c09b0de900ae04d9016805313d4363400b80161b1a012d0570d6d008e82b86ba803f415c35c40178c920732009cc1d00a90046321801e801f193c5f1400d801a0a22004c2cd068d001e0f38828800739e473d88af0d09000601180010006199c415867116ce07fc54384f305fe008c00080030cce20ac3388b6703fe2a1c5f581bb0bae2a3c54884f30cde315400383eb1362192422d801712220d64004867514f604c41ce85470af6191c41b8bdf11ca2f5c3b5802d110e0a9c00880428013000c01180010cce20ac3388b6703fe13cc543800707d619244888beb0cba198c0264007804600042488be7001e00240098023000219c4333882b00062d9c0ff854714f6126c5438beb0376175c279800713921cac5aa801710b21924090802906021cd430a861d00720f3451240078046000462a80030cce20ac3388b6703fe2a1c5f584f300122f5c5f3800f0026175c54885470b8216ac5898a7b093606ec32e86630446221c36f8007004a0c0438d86170e2227f409a816b0bee18c415480e50ed100965f581bb04760094121805302d22032003cbe7001e00240098d890b66008c0008667105619bc338862f0bea000c5b381ff151e088c36f85ad0fee191c6ff8e1515de0d247bc8e8f0c4600cc79d859518aa2a1c5f584f317ae3c9c27a85130d8e10d436b847d1e5e02fc7c08f9b0dd639947fc85d70a8e126c0dd900d205a415c6ce812107e2026472880250602185c6ba80cf000d00a60298bbe800f001c246402597d619145df40138006008c0008667105619c45b381ff150e2fac2eb84f30a8e170424d81bb019a0c2c0098beb005202643228bbe8013008c00080030cce20ac3388b6703fe2a1c5f585d718aa13cc007854716262f9c24d81bb0cde) (ReplayFast.packedGroup 5 0x1f44172876d174a2e7c5b385d7002a2f74010801f17d5008653a81e512360cec2ec85e506b213cc2a5828d12f1006600a8bdd0d3e000400c800517d606ec2eb8673003a2ebc32280828033000400a8be917be1f445b3800517d6175c5ee81ef161e0ae434f8673174a288400f82cf04c2246c322801909e613bc4bc81dd0a1e125417280210fa9006600a8bdd03de00145f582fb03ca000416782610376175c3c98083137e143c1ac849500320cec29740218036224a00fc1ef000219cc167826104c60a442778062803b0bec40b80d3090d00465f58645037607bc02f84a101a60952006c00d0941003e0fc893f0c0d00263768ae100a201943ff894b13ea008c004901d203e1fec5808af0800b07bc000800f094e001433780d700e20e0c2da8b89092a2f7c02282dd05ae2fa44cf831916ce0b7c22c83f100220f8c0474005801e00545ee81ef17d22a1c53a891b000a0b6400e801f083100160008e91002a36242d981ef17ba0bec01c8119000a29d448d803b1aea001c28988bf154a087c2ca800f00f63cec36b8be9006612047c68a8716ce3fe47db8e6517be37f44cf860106322c3c00483611ef20b6c49c834b13ea2db426c8e510121007e6548a3a803b2fa45b389490e1a0c64505400597d200cc0498a8716ce003c17d81ef06f6003400e82d9060e16e42e3824d0cbe00140258be9150e129c4cf831908b224b44a4823d07662e3402a8388800b06a40238417011a238c03f83d712f2180c1f48aed06a60cf400289e10c6603aa00ec00f07aa2fa4019809309023e342818039150e2d9c08c8ff91f6e01ec73280151b1216cc5ee80011d222f7c6fe899f0c022c3c0ea8f7915e20d2c28988bf15da2a9408d80e71c2a0074577900b0c460ab45b686ed0046252c0328ae11aea155c03a400f83de00045f48b67150e003c33780d700e2021c24a8b8917be0b941a28b0f12362854367400f801e00e45f48a87003e3de44db85be803f3edc5f4803309023e34281803902323fe400a8d890b6600a40008e911e4e10d473282fb17ba07bc00f803900023a4400a8bdd1b123c9c5f480330126010c3fb85df1f6e12047c68503150e2d9c08c8ff90b6600a421a82fb03de385411e808900fa2adc45f8aa50a922db437680251c2a022403e88bf154a2fa42818a871ff22c3c1a58aed004100966ff8aef0c4619f4032894b0046402c4108967003a2bb44bc88e30e7a0e3421283e9009d007e79d8a751236165436b821f007635d45b680070dda144c45f8aa5040201944a58023005a402c01281e5088e0ed400f898f00ee0b6c01589311f2a29dc3ff89f5010238542be404f9626))) (q (q (ReplayFast.packedGroup 4 0x1db420684f3006d000e5f4800517d6024c00080150006001c005896705062f1c00e867303de0b64278850f11161ce420087c909e62d9c17d83fb045a164c01a804b094e2f7400881e514ea06ec2eb891b12f2234c00b835906a217643878009082d002e5f582fb178e2f5c1c383a30fd6004c1964007802a2f740f7800517d60bec00c8093000600440f28a7500022f1c00e865f0cca19cc72887f705b2191401c8be903763edc8068d891d223c9c48d8d7500823de400384f112ce164c7fc850f007a00d409280531546385400540079e7616cc01480011d2210d42ca86d709023e345b682ef17d6191473281bb0bae403401c854f01ca1794013898f000e192c45f87ad13ea2a9402c4003802a2f740f7800517d60bec0dd86450126000c00681e514ea2f1c5f484a7003e2f7c3e88b670bae246c00485d90bca0d6427984f112ce152c4bc850f074600fc2b6856f006a059413740099272003c54883188007007c0008e91002a36242d98dfd03aa144c45f8aa509ce00642408f8d17d239947db8005201a2f7401c8f270a92000c0028beb0c8a024c0dd82fb10421282001cf3b0b2a246c5088d75008201cc7bc820100ca252c1bf8ff90012000c011401f800a2fac0dd864505f628845f48bdf000219cc0f78bc7090e034c24a852f009a) (ReplayFast.packedGroup 3 0x1cdc5c1891b04ae2e7c16588170f4a01ba002c00317ce291c4db8be911ca1d3c0028bdf000e19cc48d8a34800f175c0018be7148e26dc17d81ef0002205c12b892709ba284c1a081be800b2f9c4db87c709ba067a001c003000a000403840058002000c06b81ef0cde2e240028beb0bae2f7c00383830b6a284c5f4834b08162d9c3e8849505ca1f5400d8892800f2f7c01c80010006035c0f7866f171200145f585d717d22d9c3e88b0f123600245ef8be90006246c58787d116ce000406b81ef0cde2e240028beb0bae289c0034009892a00c4172852f0f2613243b684f3144608c40174007892a00c4172852f0f26)) (q (ReplayFast.packedGroup 2 0x1bfc2da8b46800b2fa4002800317ce26dc17d81ef148e239448d8257000e19cc020400797d200042b2881706322f7a002c00517d62fa401c8a8700061d3c5f38a47136e0bec5b58001000e19cc46383df04ce1374423806107f617b45ef400780722a1c0018be7148e26dc17d8b6b03de00041678267045a) (ReplayFast.packedGroup 1 0x17c62f6c0018be500022f82001cbe1000a0004038800317ce2f7c33781ef01ae2fa40248a1904c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000800a000004040001400000000000810008000000090000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000800a000004040001400000000000810008000000090000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a000004040001400000000000810008000000090000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 55, 87, 100, 107, 154, 156, 174, 182, 205, 207, 219, 234, 243] 0x804000800a000004040001400000000000810008000000090000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
    exact (j5.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
