import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xdcdb2362)) (leaf 0x340380600a113826048020)) (.fork (.fork (leaf 0x108159) (leaf 0x144e82502)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x110e1a268)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x2b3)) (leaf 0xde19c27847)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xf85e925a)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x161ebc576)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x12ce52278)) (leaf 0x1e6354698c3)) (.fork (leaf 0x16a2744c895) (leaf 0xc05792f0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x129822)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1478de)) (leaf 0x1f63cc69873))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1388c0)) (leaf 0x1ae324638c3)) (.fork (leaf 0x1922a444809) (leaf 0x1ea3cc6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x105603262)) (leaf 0x1722dc59837)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x151872)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x139e6c280)) (leaf 0x1b235c64859)) (.fork (leaf 0x1422744681d) (leaf 0xcf597242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 12 6 (by decide))⟩,(low h 80 [78, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(bitC h 43 0 3 (by decide)),(prev h 42 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 27 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(start h 1 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 20 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 50 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 35 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 24 3 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 39 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xe2dbe24e)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x149e8c516)) (leaf 0x2023c4778e9))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x13683c)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x2022043f879) (leaf 0x1ee35c5b897)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xff5f725e)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1696cb594)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0xda1442680d) (leaf 0x13466127c)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1422644b889) (leaf 0xc758730c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xf05d9256)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xea19431845) (leaf 0x15b6af292)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x125643274)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x13e23c4580f) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x133836)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1816fb2a8)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x13f677282)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1be27c4d88f) (leaf 0xd65a5348))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 14 4 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 43 7 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 22 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 52 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 37 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 18 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 33 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 40 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xdfdb824c)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1448d8)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x113e2026a)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021e43b869) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xfbdf025c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1656c3584)) (leaf 0x2023fc7d8df))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x13165b27a)) (leaf 0x1b235462855)) (.fork (leaf 0x16e27c4c897) (leaf 0xc3d802fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x12a8a4)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x156ea6290)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x12163b272)) (leaf 0x1a232463889)) (.fork (leaf 0x19a2744888d) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x10960b264)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x17a6ed2a4)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0xc214427811) (leaf 0x13be704de)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xd2d9e33a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 13 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 28 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 21 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 51 6 (by decide))⟩,(up h 127 [128, 125, 111] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 36 7 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 47 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 32 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 25 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 39 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xe5dc4250)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x14d693524)) (leaf 0x1f63d4798d3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13783e)) (leaf 0x19631c61883)) (.fork (leaf 0x18622c41803) (leaf 0x17a2ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1025fd3f8)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x16f6d729e)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x13766727e)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1b22e44c889) (leaf 0xcb58f240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xf45e1258)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x15eeb6294)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x128e4a276)) (leaf 0x1c234466851)) (.fork (leaf 0x1a224446889) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x10de14426)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x1568fc)) (leaf 0x1622bc1882f))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x141e7c4f6)) (leaf 0x1de39c718c7)) (.fork (leaf 0x14227c4e891) (leaf 0x12581a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 15 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 44 7 (by decide))⟩,(up h 121 [122, 125, 105] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 23 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 54 5 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 38 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 19 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 49 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 34 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(prev h 26 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 41 5 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x12689c)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x145e84506)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x111e1c268)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x2bb)) (leaf 0xda1ac32863)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x12e8ac)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x14c8e8)) (leaf 0x2023f47d8f5))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x12f65727a)) (leaf 0x1e635c69853)) (.fork (leaf 0x1aa2744a815) (leaf 0x11e88c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xea5cd252)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1546a128e)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x11f637270)) (leaf 0x1ce35c63847)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x106e06262)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x1776e72a2)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x13ae6e4da)) (leaf 0x1c23646a899)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xd159b244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 13 1 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 27 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(start h 5 (by decide))⟩,(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 36 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 16 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 46 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 31 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 24 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 56 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 39 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xe3dc037e)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x14c691520)) (leaf 0x2023c4688b1))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x11762744c)) (leaf 0x2023045e8b9)) (.fork (leaf 0x2022043c861) (leaf 0x17a2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x130830)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x16c6d129c)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13f8ce)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1722644a889) (leaf 0x120890))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0xf25dd256)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x15deb4294)) (leaf 0x1fe3dc798d7))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x126e46274)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x16224447889) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x10ce12422)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x184f022aa)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x140e7a284)) (leaf 0x1e639c718a3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xd85a9248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 14 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 44 5 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 29 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(inc h 18 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 33 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(prev h 26 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 41 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xe0dba24c)) (leaf 0x10e1a5)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x148e8a512)) (leaf 0x1fe3bc738af))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x114e2226a)) (leaf 0x1822fc5789f)) (.fork (leaf 0x104a07) (leaf 0x17e2bc4f88f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x12f82e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1686c929a)) (leaf 0x2023e460881))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x13365f27c)) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11f88e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xee5d53a8)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1498e2)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12363f272)) (leaf 0x1b234464889)) (.fork (leaf 0x19a2b44680d) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x10a60d264)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x17def42a6)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x13de74282)) (leaf 0x1ba3546685d)) (.fork (leaf 0x17e2844f897) (leaf 0xd4da2246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 13 7 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 28 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(conC h 1 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 52 5 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 37 4 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 17 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 32 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(inc h 25 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 40 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0xe6dc638a)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x10218428821) (leaf 0x14fe9828c)) (leaf 0x1f63dc79873))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11b62f26e)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x15224444809) (leaf 0x1f63cc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1035ff3fc)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1508f0)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13866927e)) (leaf 0x1b235c6a859)) (.fork (leaf 0x17627c4d893) (leaf 0xcd593242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x12d82a)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x160eba296)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x13c848)) (leaf 0x1ae354698c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1348b8)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x1578fe)) (leaf 0x1722dc1c837))) (.fork (.fork (.fork (leaf 0x1b21642a849) (leaf 0x142e7e4fa)) (leaf 0x1ee39c53867)) (.fork (leaf 0x14227c4c821) (leaf 0xdbdb035e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(prev h 15 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 45 5 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 30 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 23 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 38 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 50 4 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 41 7 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xdd5b3364)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x145683504)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x11161b268)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x2b7)) (leaf 0xea1cc2a853)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xf95eb25a)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1626bd578)) (leaf 0x1fe3ec798bb))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12de54278)) (leaf 0x1e635c698c3)) (.fork (leaf 0x1aa2d44c895) (leaf 0xc157b2f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xe95cb252)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x15369f28e)) (leaf 0x1e634c59873))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x11e635270)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x13623445883) (leaf 0x1ee3cc738e3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x105e04406)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x176ee62a2)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x13a66d4d8)) (leaf 0x1f23646b859)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x122894))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 12 7 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 42 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 27 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(start h 3 (by decide))⟩,(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 20 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 50 7 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 35 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 16 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 46 5 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 31 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 24 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 56 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 39 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0xe35bf24e)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14be9028a)) (leaf 0x2023c4778b1))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x116e2626c)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x2022043e879) (leaf 0x17a2ec4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xffdf83ee)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x14e8ec)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x19a17426845) (leaf 0x134e6227c)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1b22644b889) (leaf 0xc8589310))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xf15db256)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x14a8e4)) (leaf 0x1f23dc798d7))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x125e44274)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x12223c46889) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x10c611266)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x15587a)) (leaf 0xba16c0e81b))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0x142854)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x124898))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 14 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 44 4 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 29 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 22 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 53 1 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 37 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 18 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 33 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 26 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xe05b924c)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x148689510)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x11462126a)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x17a2b44e88d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xfc5f13e0)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x165ec4586)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x13e8cc)) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xc4d82302))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xed5d3254)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x157ea8290)) (leaf 0x1f23d4798d5))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x12263d272)) (leaf 0x1d232463889)) (.fork (leaf 0x19a2b44e88d) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x109e0c264)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x153876)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1418d2)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14227c4d88f) (leaf 0x123896))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 13 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 28 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 21 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 51 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 17 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 32 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 25 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xe65c5388)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1468dc)) (leaf 0x1ea3cc59873))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x11a62d26e)) (leaf 0x1c632c61883)) (.fork (leaf 0x18628c41803) (leaf 0x17a2ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x102dfe3fa)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x1706d929e)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0xde17c2884f) (leaf 0x137e6827e)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x121812))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xf55e3258)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x14b866)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x129e4c276)) (leaf 0x1e234466851)) (.fork (leaf 0x1a228448889) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x10e615428)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x188f0a2ac)) (leaf 0xea1cc1a833))) (.fork (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x14267d4f8)) (leaf 0x1ce38c63867)) (.fork (leaf 0x1c22844f89d) (leaf 0xdb5af24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 15 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 30 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 23 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 38 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 19 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 34 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 26 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 41 6 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xdf5b724c)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x146685508)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13583a)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x2bf)) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xfb5ef25c)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x164ec2582)) (leaf 0x2023f47d8bd))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x13065927a)) (leaf 0x1ba3646a855)) (.fork (leaf 0x10e195) (leaf 0xc357f23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xeb5cf252)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xe619431823) (leaf 0x1488e0)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x139842)) (leaf 0x10d1c7)) (.fork (leaf 0x19a2b44688b) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1328b4)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x152874)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13b66f4dc)) (leaf 0x1f23646a899)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xd1d9c336))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 13 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(start h 7 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 21 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 51 5 (by decide))⟩,(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 36 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 16 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 32 0 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 39 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x128820)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x14ce92522)) (leaf 0x1ee3d479873))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11862926c)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x12622c41803) (leaf 0x1de39c578a7)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x101dfc260)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x14f86e)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x136e6627e)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1722844c889) (leaf 0xca58d240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x12c8a8)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xda19422825) (leaf 0x15e6b5294)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x13b8c6)) (leaf 0x1e2344668c9)) (.fork (leaf 0x14224446889) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x10d613424)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x185703604)) (leaf 0xee19c1b827))) (.fork (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x14167b4f4)) (leaf 0x10d1e3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0xd95ab248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 44 6 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 29 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 23 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 38 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 26 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 41 4 (by decide))⟩,(bitC h 48 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x12781e)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x14968b514)) (leaf 0x3dc3f8780ef1d43986706e))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x11562326a)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1ea3545a895)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xfedf625e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x168eca592)) (leaf 0x20238460881))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x133e6027c)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xc6d8623e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x12b826)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xd219431845) (leaf 0x15a6ad292)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x13a8c4)) (leaf 0x1da3346584d)) (.fork (leaf 0x15e27c4888f) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x10ae0e264)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x154878)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0x13e675282)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1be2fc5089f) (leaf 0xd5da4246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 43 6 (by decide))⟩,(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 28 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 22 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 52 6 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 37 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 4 (by decide)),(inc h 25 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 40 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0xe7dc8250)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x150e9a28c)) (leaf 0x1f63cc718d3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x11c63126e)) (leaf 0x1aa334648c5)) (.fork (leaf 0x15226444809) (leaf 0x1ee39c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x131832)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1736df2a0)) (leaf 0x7506a))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x140850)) (leaf 0x1c23646b899)) (.fork (leaf 0x17627c4d81b) (leaf 0xce595242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xf75e725a)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1616bb574)) (leaf 0x1ee35c5b877))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x12be50278)) (leaf 0x1ae35469893)) (.fork (leaf 0x1aa2644a893) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x110619268)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x18c7112ae)) (leaf 0xda19426845))) (.fork (.fork (.fork (leaf 0x1b21642a819) (leaf 0x144681286)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1822844f821) (leaf 0xdc5b1360))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 15 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 45 7 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 30 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 55 6 (by decide))⟩,(filled h 52 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 20 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 50 5 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 35 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 27 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 42 3 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xdd5b324a)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x145683286)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x110e1a432)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x2b5)) (leaf 0xba16c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xf8dea25a)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1626bd296)) (leaf 0x1fa3ec798bb))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x12d653278)) (leaf 0x1e635469893)) (.fork (leaf 0x1aa2744c895) (leaf 0xc0d7a2f2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1298a2)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xce19431823) (leaf 0x152e9e28e)) (leaf 0x1e638c59873))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x11de34270)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x11e23445883) (leaf 0x1ee3cc6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x105e04262)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1518f2)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13a66d280)) (leaf 0x1f23646b899)) (.fork (leaf 0x17a2844e81d) (leaf 0x122814))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 42 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(prev h 27 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(start h 2 (by decide))⟩,(cycle h [41, 42, 45, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 20 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 50 7 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 35 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 46 4 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 31 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 24 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 56 1 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 39 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xe2dbe37a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1458da)) (leaf 0x2023c4778d1))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1368bc)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x2022043f841) (leaf 0x14227c4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xff5f73ec)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x14e86c)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1346614c0)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1722644b889) (leaf 0xc7d8830e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xf0dda256)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x14a864)) (leaf 0x1f23dc798e7))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x125643484)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x15e27c4780f) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1338b6)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x181efc2a8)) (leaf 0xea1541a815))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0x13f6774ec)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x124818))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 14 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 22 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 53 0 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 37 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 18 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 33 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 40 7 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xdfdb836e)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x148689288)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x113e2043e)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1021e434859) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xfbdf03de)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x165ec4298)) (leaf 0x2023fc778df))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x13e84c)) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ae27c4c897) (leaf 0xc4581300))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xecdd2254)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1576a7290)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x121e3c272)) (leaf 0x1b232463889)) (.fork (leaf 0x19a2b44888d) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x10960b414)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x17aeee2a4)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0x1a21842884f) (leaf 0x141852)) (leaf 0x1c23746a89d)) (.fork (leaf 0x14227c4d897) (leaf 0x123816))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 13 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 28 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 21 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 51 7 (by decide))⟩,(up h 127 [128, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 17 3 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 47 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 32 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 25 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xe65c5250)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x10aa13) (leaf 0x14685c)) (leaf 0x1f63d479873))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1378be)) (leaf 0x1c631c61883)) (.fork (leaf 0x14624c41803) (leaf 0x1722dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x102dfe260)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x16fed829e)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0xbe14427847) (leaf 0x1376674cc)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xcbd9031e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xf4de2258)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x15eeb656a)) (leaf 0x1ee3cc6b877))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x12964b276)) (leaf 0x1e234466891)) (.fork (leaf 0x16228448889) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x102131) (leaf 0x10e615266)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x1887092ac)) (leaf 0x720dc1a833))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x14267d284)) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1822844f89d) (leaf 0x12589a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 15 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 45 0 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 23 5 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 38 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 19 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 34 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 23 0 0 (by decide)),(inc h 26 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 41 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xdedb624c)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x146685286)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x111e1c436)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x2bd)) (leaf 0xee1cc33863)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xfadee25c)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x164ec2298)) (leaf 0x2023f47d8dd))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x12fe5827a)) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0xc2d7e23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xeadce252)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x148860)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11fe38270)) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x15a2444688b) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x107607262)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1776e75cc)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x13b66f280)) (leaf 0x1b235464859)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xd1d9c244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 13 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 42 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 27 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(start h 6 (by decide))⟩,(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 21 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 51 5 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 36 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 16 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 31 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 24 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 56 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 39 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xe45c124e)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x14ce9228a)) (leaf 0x1f63dc7a8f3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x117e2826c)) (leaf 0x2023045c8b1)) (.fork (leaf 0x20220430841) (leaf 0x17e2dc578a7)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1308b0)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x16ced229c)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13666527e)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1b22644a889) (leaf 0xc9d8c240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x12c828)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x15deb4566)) (leaf 0x1fe3dc798b7))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x13b846)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1a224447889) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x10d613266)) (leaf 0x17a2ec5989b)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1857032aa)) (leaf 0xea1941a825))) (.fork (.fork (.fork (leaf 0x1aa15429845) (leaf 0x14167b284)) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xd8daa248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 14 7 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 44 6 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 29 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 38 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(pinD h 19 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 49 5 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 26 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 41 4 (by decide))⟩,(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xe0dba372)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x14968b288)) (leaf 0x1de39c5786f))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x114e22442)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1021f43685d) (leaf 0x1ba3544e895)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xfe5f525e)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x168eca29a)) (leaf 0x2023c460881))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x13365f4bc)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xc658523e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xeedd63aa)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x159eac292)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x13a844)) (leaf 0x1d236464889)) (.fork (leaf 0x13e2444788b) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x10a60d418)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x17e6f52a6)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13de744e6)) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1be2844f88f) (leaf 0xd55a3246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 13 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 28 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 22 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 52 6 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 37 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 17 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 1 (by decide)),(prev h 25 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 40 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0xe75c738c)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x15069928c)) (leaf 0x1ee3cc71873))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x11be3026e)) (leaf 0x1aa334628c3)) (.fork (leaf 0x19224444809) (leaf 0x1ba354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x103e003fe)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x172ede2a0)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1386694d0)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x17627c4d88b) (leaf 0xcdd94242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x12d8aa)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1616bb296)) (leaf 0x1ee39c6b877))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x13c8c8)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x10fe18268)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x18bf102ae)) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0xf21642a819) (leaf 0x143856)) (leaf 0x1ce31c53867)) (.fork (leaf 0x14227c48821) (leaf 0xdc5b124a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(prev h 15 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 45 6 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 30 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 23 7 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 55 5 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 38 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 50 5 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 27 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x12681c)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x145e84286)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x11161b434)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x2b9)) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x12e82c)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x14c868)) (leaf 0x10ea1b))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x13d84a)) (leaf 0x1e635c69893)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11e80c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xe9dcc252)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x153ea028e)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x11ee36270)) (leaf 0x1ae31c61847)) (.fork (leaf 0x15623c45883) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x106605262)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x176ee65ca)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x13ae6e280)) (leaf 0x1b235c4c859)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xd0d9a244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 13 0 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 42 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 27 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(start h 4 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 51 0 (by decide))⟩,(conC h 6 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 16 4 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 46 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 31 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 24 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 56 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 39 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xe3dc024e)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x14c69128a)) (leaf 0x2023c4748d1))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x11762726c)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x2022043c871) (leaf 0x17e2ec4f89b)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1005f93f0)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x16bed029c)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x134e624c2)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1422644a889) (leaf 0x120810))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xf1ddc256)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x15d6b3294)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x126645274)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x14224447889) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x10ce12266)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x1558fa)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0x1428d4)) (leaf 0x1e639c718c3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xd7da8248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 14 6 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 44 5 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 29 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(prev h 22 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 53 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 37 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 18 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 33 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(inc h 26 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xe05b9370)) (leaf 0x3483905a0a814a28842024)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x148e8a288)) (leaf 0x1e23bc738af))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x114621440)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x102a03) (leaf 0x1da3345688d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xfcdf225c)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x14d8ea)) (leaf 0x2023fc60881))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x132e5e27c)) (leaf 0x1ea3746a855)) (.fork (leaf 0x16e27c4b893) (leaf 0x11f80e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xeddd4254)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x149862)) (leaf 0x1fa3d4798d5))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x122e3e272)) (leaf 0x1b232462889)) (.fork (leaf 0x15a2744680d) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x109e0c416)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x1538f6)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x1a214427811) (leaf 0x13d673282)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1be2844f89b) (leaf 0xd45a1246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 13 6 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 28 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 21 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 37 3 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 17 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 32 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 25 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 40 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0xe6dc6250)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x14f69728c)) (leaf 0x1f63dc798e3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11ae2e26e)) (leaf 0x1c634c61883)) (.fork (leaf 0x13224444809) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1035ff260)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x150870)) (leaf 0x6d05a))) (.fork (.fork (.fork (leaf 0xde17c2780f) (leaf 0x137e684ce)) (leaf 0x1b235c6a899)) (.fork (leaf 0x13e2744d81b) (leaf 0x121892))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xf5de4258)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x14b8e6)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x12a64d276)) (leaf 0x1a233448851)) (.fork (leaf 0x1a22c448889) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x134838)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x15787e)) (leaf 0xee1cc1b833))) (.fork (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x142e7e284)) (leaf 0x1de39c63867)) (.fork (leaf 0x14227c4e821) (leaf 0xdbdb024a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 15 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 45 4 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 30 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 23 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 44 (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 38 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 19 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 34 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 41 7 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xdf5b736c)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x144858)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x11361f26a)) (leaf 0x17a2ec5683d)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x63e)) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xfb5ef3dc)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1656c3298)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x130e5a27a)) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x13e2644b893) (leaf 0xc357f2fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x12a824)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1566a5290)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1398c2)) (leaf 0x19231c62889)) (.fork (leaf 0x15a2744888d) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x108e0a264)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x1528f4)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x13be70280)) (leaf 0x1b23544c859)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xd259d338))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 13 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 28 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(finish h)⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 21 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 51 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 36 6 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 47 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 25 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 39 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1288a0)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x14d69328a)) (leaf 0x1f63d4798e3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x118e2a26c)) (leaf 0x18e31461883)) (.fork (leaf 0x14622c41803) (leaf 0x1622bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1025fd260)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x14f8ee)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x136e664ca)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1b22844c889) (leaf 0xcad8e240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xf3de0258)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x15e6b5568)) (leaf 0x1ee3cc738b7))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x128649276)) (leaf 0x1a233464851)) (.fork (leaf 0x16224446889) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x10de14266)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x15687c)) (leaf 0xde1ac1782b))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x141e7c284)) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14227c4e899) (leaf 0xd9dac248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 44 7 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 29 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 23 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 38 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 19 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 49 6 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 34 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 26 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 41 5 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xe25bd24e)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x149e8c288)) (leaf 0x10d1ef))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x115623444)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1be35c4f897)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xfedf63ea)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1696cb29a)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x133e604be)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ae27c4b817) (leaf 0xc758723e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x12b8a6)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xd219431825) (leaf 0x15aeae292)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x10813f) (leaf 0x124e42274)) (leaf 0x19a32c4684d)) (.fork (leaf 0x15e27c4788b) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x10ae0e41a)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1548f8)) (leaf 0x7a0d40e815))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13ee76282)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e26c4b88f) (leaf 0xd5da4346))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 14 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 43 7 (by decide))⟩,(bitC h 54 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(prev h 28 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 22 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 52 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 37 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 3 (by decide)),(inc h 33 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(prev h 25 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 40 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0xe7dc838e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x14785e)) (leaf 0x1f63cc71873))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x138840)) (leaf 0x1aa33462845)) (.fork (leaf 0x19226444809) (leaf 0x1b235c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1318b2)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x173ee02a0)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1408d0)) (leaf 0x1c23646b859)) (.fork (leaf 0x1422744d895) (leaf 0xced96242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xf7de825a)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x161ebc296)) (leaf 0x2023e47a8d9))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x12c651278)) (leaf 0x1ae35469853)) (.fork (leaf 0x1aa2d44a893) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x110619430)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x18ff1862e)) (leaf 0xea1942a845))) (.fork (.fork (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x144e82286)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c22844f821) (leaf 0xdcdb224a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(prev h 15 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 55 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 20 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 50 6 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 35 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 27 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(inc h 42 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x334e21385e9081d3346236872d08cd333e330865905bd33362bc857d1861332e35681310dda04b2664c24b0d71331e35a859b1816167a661c6b7198633160ee81d9185d330e63f86b69983078c0f08c2e997f07140e58c32997b2bfc5874baf975e256265dcbaf12ad32e65d78954996f2ebc4a94cb5975e2542635cc6b10ed32ce6358874996331ac4394caf98d621c2656cc6b10dd317e62f88689957317c4334ca998be2192653cc5f10c5329662f886098c7318c4264ca398c6212a650cc631091327e6318846993b318c4224c9b98ea20f264ccc610fd9325e63087ea992b31843f44c9398c21f9a648cc6d0f95319e63387ba991f319c3dc4c6998d21eb262ecc690f5531c63ce8c7118ba1e3a646cc710f15322e352854a99131a8420b4c878d420e2a642c6a3006d320e10f86b69903060c35c4c7f842e082a63ec2bd058e1aec63dc42108d531e6237841508b931de4b5854912d92ebe4a68c3d129d2cc635881a7166206ba62cc6ab08ba1c5422d4c538f861f1462ac38900ca1ad2631c8411876210a62fc85d10be316e216842f0d5a032435d4c5790f221ec632c4470d5531ae4358c4310d92eb6417882d100e1ba44044c7598ea20744154c7598ea2eb463087ef18de1f8463587d118ce1f046328c5718b6317c6318c5518a62c34585875098a7314c3af4c5598aa1db2631cc630eed317e62f878498b7316c3ca4c5798ae1e92632cc650f652eb66308c6f18da319c6348803100a1fcc3f687dd0fbe1f543e687bb0f5a2eb462e8c590f1a1e3c3c4877d175e1dea5d6c79d175a1e6263acc6118de31b440c881b100e202463987ff0fda1f7c3e587c30dc21f12639c809100e1fc437387f298e331c43bc8c370ef531c662c877c975b0f7c3544c618fc631043f24c6f98da31ac3e74c6d98da31bc6308c5d18b21e7c3d087990f1a1e3c3c4877d175a1dea637cc690f5d31b663387bc98d731ac6348c650f6131ae63387be98d31e9c61f87a898cf1ed461c87b698cb315c63087a298af316c62b879298b7317c62d878298bf318c62f877498c7318c6328b0b16121d3a632cc530eb9318e62a876a98c3315c62e879098af316c62b878098b7317c62d877298bf317c6308b09160e1d32630cc530eb5317e62a876898bb315c62c877e98af316c62b877098b7316c62e8b07160a1d2a62ecc530eb1316e62a876698b3315c3b78c5918b62c0c580874698b7314c3aa4c5998aa1d8a62bcc5718b22c14581874898b3314c3ab4c578eca3156351876098a71a7c3a94c5180121c4c0054c4f80121c440054c4d80121c3c0054c4b80121c340054c4980121c1c0054c4780121bec0054c45800a1b6c0034c43800a1b640034c41800a1b5c0034c3f800a1b540034c3d80021b4c0014c3b80021b440014c3980021b3c0014c3780021b340014c358d4a1a843634c338d461a7c3624c318d421a943614c2f8d3e1a8c3604c2d80161a740044c2b80161a6c0044c2980161a640044c2780161a5c0044c258d26002a611c69100153086346800a983f1a2c0054c1d8d12002a60dc67f00153066314800a982f189c0054c158c4a002a609c62300153046310800a981f156c0034c0d8ab2001a605c557000d30262aa8006980f154c0034c058aa2001a601c54f000d300629b800297ff14d40014bfd8a66000a5fdc53100052fe6297800297ef14ac0054bf58a52002a5f9c441000d2fc621f800697df10f40034bed8876001a5f5c439000d2fa621b800697cf10d40034be58866001a5f1c431000d2f86206800297bf102c0014bdd8812000a5edc40700052f66202800297af0ec40034bd5875e001a5e9c3ad000d2f461d58006979f0ea40034bcd874e001a5e5c3a5000d2f261d18006978f0e840034bc586ee001a5e1c375000d2f061b98006977f0dc40034bbd86de001a5ddc36d000d2ee61b58006976f0da40034bb586ce001a5d9c365000d2ec61a38002975f0d140014bad8686000a5d5c007068200125d4c007067e00125d3c007067a00125d2c007067600125d1c007067200125d0c007066e00125cfc003066a00025cec003066600025cdc003066200025ccc003065e00025cbc003065a00025cac0090656002a5c9c0090652002a5c8c009064e002a5c7c009064a002a5c6c0090646002a5c5c0090642002a5c4c31b00112e1e1898008970b0c440044b83859e00225c0c2cd00112dfe11c800896fb08dc0044b7b846a00225bcc19d00092dde0cd800496eb06640024b73832e00125b8c19500092dbe0c9800496db06440024b6b82da00025b4c16b00012d9e0b4800096cb059c0004b6382ca00025b0c16100112d7e069800496bb03440024b5b819e00125acc0cd00092d5e065800496ab02ac0004b53815200025a8c0a700012d3e03d8004969b01e40024b4b80ee00125a4c07500092d1e0398004968b01c40024b4380de00125a0c06d00092cfe0298000967b01440004b3b809e000259cc04d00012cde0258000966b01240004b33808e0012598c04500092cbe0218004965b01040024b2b804e0002594c02500012c9e0028023000d2c960028021000d2c8e002801f000d2c86002801d000d2c7e002801b000d2c760028019000d2c6e000801700052c66000801500052c5e000801300052c56000801100052c4e000800f00052c46000800d0005) (q (ReplayFast.packedGroup 6 0x34fc5684c5398a61f1a702ce050fad38fe2b286b09c7b044437581149c7726f40e689be9c0730e40ee8e029c7323dc26c88f89c6f283c2dc8a109c6b1adc6628219041d38ce28f835d08d938c64998c73126138be482890711ee23e447586f911c538b626286ac9c571adc10486e5042138a628f84f69c4f0b1c3594e25818e0a0a711c6b1035e1b740d54e2199b60b8a70fc6ad025e381c1418b431b9d3876062851b0d59386e2da85b10d95386635380950dba024270bc6b903020bac1374c9b8d5a04cc0974cff8d5a0e7467f4c738a421aba630c2310d5231be1ce83e297b72f6c35f4c6d8856118a63acd031b71325e0fc85b90d6932661b18c63837a1aca62fc27f0d7531ae61b83489a6b34d43564c71937a075c4df4e139c2631c46358c5f1946216c6318c99192e31d46368c6f18c220f441f8c7319361fcc3f8882f105a1f0c3e28085077e1a9a64dc7cb0fbe326c3f9882f0faa0f4c3544c9b8fda1f6c3f58801102a20744134c97992e1fec64d8bad1021326664d8bad193220544148c75107d31c662b88849c27221c44b4c6998ae220a651cca318d2319c4148e131932205a634c83b18ce20744124c679c26204c4088c731c2b32543fb4e13992a325c3fe4c95992a384c70a8c6718d238446384e1598a61f22709ce050fb13846354879906c61e5a707c93f188e2502706c979188a25ea705c6a9147e178c5204de78d722a8c6db8aa49a7f1ae469f8acf1bce2b3269fcd3f0d7d32465778c4f15e1382657b8c5115f1326664b88011932381463787dc992f325c7048c531921382670287da98a71f0c62986a700c61f1263bc6b312da25ac63b818f0d75381e09586ac9c0b1f4c6b887d49c07016c02a4e01988230ca6ffc42108d137f60468091165e025c6194dfb8baa17443654df99bce18b41704df7987a05dc0b74df5950e0a545444df38d522f2c5ea83e49be3118c5f284669bdf149421284629bdb1afc32387410c9d37ae09886ac9bd31af415e82a89bcf0bbc35c4de585ba1afa6f1c51f07c5378622c86aa9bbf07a435b4dc78d520f9c6e38ddd87e230d26edc0f501ee30ba6ecc6b1035e2cc435c827704de2ddc5ae8c329baf0f343534dd585ea04e40884dd381ee01526e8c13501ea02bc08a4dcf851a0a3c6194dcd84b609646174dcb8d6607042f186a89b9315bc2bb8c349b8f1aa41f38bc707c52d5e35d8b5716be0a026e2ccbf0351370e2cd86b49b8304dc6194dbf8a16143c353822500c202326dec5cb0b9e30d26ddc47f0d9536e608786df022536de15a86bc9b6b0a8c35e4cc999920a8a6d9c8f7028223e26d8c9e50b1a279a6d7c48f09161b2a6d6c48d09261b2a6d5c4271861367e357850b1b3d34fe5668acf1a7e196c35a4da989be136c3654da788d61c642344da58d5e147425284fc9b47142c27c4da18b8e170461a4d9f8d5e11141da851f1a61367669286469b3706ec3594d99915e230a6cbc8f7027623e26cac44319e5364e33685851b2315146c7c5af0e3e16a26c6c6af088a14026c5c6bd049e0af46bf4d898b461ad26c3c61b1b01342e1228d0a9b0b16bc39085ac9b070a5c3644d818d7a0a8438482a49aab1af415e8d5498fb0b1463e4d7f85421af26becab718962ae2687cbcb1a1d35ee5438a890c1e184461a4d79986a14f42d14d77847e1ae26bac64b0e7219426b9c6b7041a1c0c1044d71873e1aa26b7c9e113ed35b65258c491499357e56c8d5e9ad71c1416f4d69899e1ab26b3c24505b5359632a864a9ac733a435d4d618b12348269dcd3b15c5357e69d8ae09a8f351c35a4d5d8886109c67e4d49847e35225edc2e10dea0b62600cc0117b535666ac83e89ab71a9c28583b50791300e3588c03180a15826acc71907d5355e0c286b89aab08f41504beb8d5611645f584569aa71aec2ff87450c05302e5e88c0b1869354635982bd0379353e35982c50379353610586b698171ac46058c0d0ac1352e17882dc9a931afc1848d0a9a6719e46994d4783e61bfc0fa4c0b97a2302a6a2c47108d5350e23884750d9535065438291151134fe56682fb159d34f62e186ca9a772b746268ade9a6b149469a4d2f9a5e1aa269cc4af095a30c269bcce90c8d34d63378d3388561312692c5871a4934c627d87390a0134be1f1872307c934b65eb8c349a5712ac2548c309a3f347c3534d298d4e142c1da83c69a4f10946184d258b0a30c2691c4630e5e1192690c2090d6d347e1e38723078934762a486ba9a37083435b4d1997aa30d268bc6ab08ae1cbc22a4bdb97b630c268ac6650cd21b2a689c2730dfe09d2685c6bf01f2342a605cc0b186934462d687430b4d343e6078c349a1b23dc09e88f8998f331c35a4d0b85da0b7a684c6b31a121c040dd4d09837e1aca683c4a50d7d341662683149a0702dc35c4d018d560d4c239845e980f169460385aa99ff1ab433884c499fb30ec24f8413081d33ee063827c99f31ab405d813099ef10a46184cf5890a122c66c4cf3884e118a678c5450b4933be2d6873d0b5533b6336857b0b4933ae2218cd299d3179c2f48c3099cf077c0ed85a519cb19b435f4ce38b5a16ac39e8cdf0d7608fc1714ce187961a9a66fc30b0cfa1ab266cc5b319b1337635b821d0416336e0f281e7185d331e663859f19b316dc61a4cd7879e1a9a66ac46719a21aec12782c10551) (ReplayFast.packedGroup 6 0x327664e88c29e6722344514cad995a227279bc88d11393cd679a8f3714293cd67988f3514013cc67988f3313d93cc663b8f3113b531de63b8f2f138931de7188c77135d38c67188f2b196232d44b14e319c62266a795cf2b196e3cb44944f2b9e523cac4894f299e4e3ca447f4f279e463c9c4744f239e463c944694f23993a3c8c4624c9d994a32744584ca5995a329444f4cad995a315c4474f758d5e113c28f83bb09ed3dce34384189ee31a1c2014f6f8d0e0e3269fc233007d3246165803c9bcf0c6401d4c95862e03ca650cca11929381665088211c0a379c41a4cad994232b464888229afb35f469f4f399e7234fa79ecd7d1e793db679c8f3c9ed72a1454a4f6995062a527b3ca8515253d965418a929ec729845394f6194c229c27afca2f18b93d765068a209eb7282c5104f59941a287a7abca0b143d3d564f089f89ea7278c4fb4f519372273a7a7c9bb139d3d364dd89d09e97327c4d24baf923a2eba7a4c91f175d3d1e47a89089e8b23cc4844f4391ea242a651c8cb11b9384e70988ba992b20846564ca1994232543fc4ca18fea203a65ecae7197932ae5728cbc99672b9c5754c6995ca2baa7a0cf411149384e7a08e13114d32be65788909e833d046348cb31956328465188589e8332bc44a4f3f995e224a65ecae9197934ee56d8d3a9a7f2b2c69f4f3d959234fa720cac71c813cee5628e409afb2a846be4f39953e35f2708ca9d1c21382e54d8e10991b2a646464c5d947a3172647ca3b191d35b651c8d6d1c1629126b6cd6d14a13cde4fe8f3593d23cce4eb8f3193823cbe4d58c779c62265a64fc969193d329e4b38ca6995325946544e0d92c232c2718ccb51c6238344af8c7712dd3836706897c9c63261c4c44baf925e2eba65dc92d197532e64958cb89c1f249c65b4cb59e5a32d470789251c6224d2707ce0f12853cb64878f2b91f63ca64728f27919e3c964608f23915a327644d8ca598ae222a656c8331c09315e6f38c57195a329442988311939315e62b887c9bcf207c648c7f51015324e3c48c929c131e1c6494cbd997a38246488af49c13382457e4cbd997a379c6488af29bcf382457d4d7d9afa2ad46f38aaa9afb35f455f4e119c222acc6f38aa89c2335f455e4c8d991a2ac46f38aa6991b35f455d4c5d98ba382c5244c5d9ada2952647cc8f1c16291a647cd6d14a5314e6298e0b1485314e6b68a4e993f327c6298c7712ed314e7068984993f261c4c84ca7994e327c63b8974993f38344c14ca7930e263a654cca9194e31dc4b94ca79c1a2602654c987131932c66588ca918ee25c2654ce0d12fd32c64c3898a975f2ebc6588e31127932c6707894a997732ec6588e31127532c67078948997332e46588e31127132c67078946996f32dc6588e31126d32c67078944995f32bc6588ca110ae32a2657cc57110138167028caf194e327c42a4e0598ae21fa649cc931c0a314c6478c5d191a3842790c35718ce1a9a78fc24b0d713c765568e27155d3c6e51a8c8314653c662f186a89b7716d42d88dbb19b13c5e61d80d5018202b278acc3906fa0dea6ffc46f1bfd3c4e61c805900a9374e61c8dd29e2319b435d86710ce633ec3564c7998f21aaa669cc3b19a533ae61d8cea98a30b0c628822f063d3c3e35383c90e36335a627c21b189e0adc18e4f0d870a310427385cd07653c2e16f86be9a27344c35c4d5d8bd23572698cd310d5d3c26620807c9e0f0b7c35f4f0585b21afa781c2e10d7d3c0613e86ba9dff13343564efd89921ab277dc4cb0d593be626386ac9def311c2964ef588be1aaa779c1f10d693bc661e85389ddf181c35d4eed8c021aea775cc4d0d013ba62fe86ba9dcf181435d4ee5989e0c72771c0910d4d3b8610886b69dbf083c35b4edd878e1a9a76dc3c90d4d3b6627e86ae9daf13e43574ed598820eca769c5a10d693b462ce86b49d9f35c435180689d9b30f40b74ecb8b3e1ad2764cc3f06f1312662485e49d8f15ac3584ec58ad21ac2761c26f0d713b0661d80ac9d7f07bc35a4ebd83e61ad275dcc4904753ae661c80549d6f02543534eb5811a1a9a759c08f0d4d3ac604986a69d5f069c3584ead986e00a2755cc45033d3aa613b86b89d4f09cc35c4ea584e21ae2751c2750d713a8614286ba9d3f0a0c35d4e9d85021aea625cc4b05a13a6e15186bc9d330a9c35e4e97854a1af274acc3b081d3a4e62381629d2304bc3564e8f835e1ac2746c1ad0d613a2e0d486b09d130aa435e4e8788b61aaa742c4550d553a0e22e86aa9d0315843584e7f88ae1aaa73ec5630d6139ee627868e9cf3159c3584e7783821aca73ac1b90d6539ce32586be9ce3314434a4e6f8c8e1afa736c4ff0d5d39ae32886be9cd3193435f4e678c921afa732c2db0d7d398e1f486a89cc330e41bd4e5f87da1aa272ec3e30d51396e1f586a89cb30f943544e578a021aba72ac3e70d51394e27d86ae9c2b13dc3574c67805e1ac41ac86aa99433284633883710722eb470a8c67106e20b441783f70d513856353881d1042203470a8e518fe21fcc04186b698cf20746334e4f941e36845084e4d8d7e19bc2528dec9c9706340c58ced0d7539261118d1a9ab71a9c1aa8d5a9c8f22a423b88aa9c8b09246174c7b88de31ea6f8ccd11be211cc61a4e438b9217343654e119c221e6a633cc67104934fe69f8ad29c83))) (q (ReplayFast.packedGroup 6 0x4345ad81109bcb0acc35c4d678d7e0bac6b34d378d7e19bc69b508d8d7e423412d8de51b99423635f82f11e0e3c0c07e8cc09bcb33046f2508b831e1aca844c81d1941421e176903698a71adc6628fdca05b0bc47794f1d8d723c748164f5f876a395a801cf1d20053f4678e8fd09e733c7479c4f1b9e363d7a800d0011e36314a646cf1d191935b678d8d6c9e7f382479f4e0f9ff6383a718ce091ff6324c71889b299533fec6544f299c12324c7948916994f3fec6534f4b9ff63d2a657ce09195d3d067048f409e63324c7fd8e091e6227fa792cc931c123fec7924cb19c12324c6584f279c12324c7934c77992638247fd8c7713b132b66498e09195942166498e091e52244264ece0919263272652ce0919263292650ce0919263282791ce0919263c8c4764ca3a0aa328a7b6cf1d1ed935f678e8d7c9e7b3c7479e4e119e3a3842705cf1d1c153d8e8008f629ec340047b04c8f9e36323a62ecf1b14623172841d00114b9355e8008a5e990332046ab86b4a10303147604e299c521aba83fc6b5186241e429d8dc2a0fb365c482507b9da21cec76550798b02160c618507796e630ca83ac6bd058a035c6bf507391ee053c47c4e8d8d62072c0168e8ca0e31ad403082f91d7d41be35f84a50ce239ba836c3950b5141ae41783f7105939463f887f31ca20edc3534da58d5e12943578da50a3a1cc427b4bc78b6e2f1c2d55069992638246528e471b31419e0e381c90d91419665f81891ced418e03080631b853ace3538eb30dbe3ac2635c35b069631aa830c6af1ca639b41dd8d38a0bf26a435989cb139a417671d89b11326267282dd0011e36299435c89a90d66267c4d889cd13be27cc5038a1b1456323c52f8a6d20b229a452e8d6d144e285c50189ef13ba271c4e48e3b13263cb282ccf1d150240ac7b58f3d1c16415e69d8f3b1abe415a7fecef90e6638b2709c50b00c21a9a82ace09110e415470950018d7a295c78f8a589c13213c68188509e3b3c7435e4c938d56324c7908e089ff73fec80086b49e3728d451990471e363ff43585047a08e1a9a82bcaed197941566578f409f873f0c35a5053857a3c02821d0431dcd4146338867d1e05413e5db8bc11cb13f767ee86b6a09b398c5da8e5c9f8f1ab41c88fc69b6f36dc35c504b82f241260c58ecc980b303460285a8a08f411c2ee82270d61411e2ed86b49a5f1aa41ce8d2ea08b36bc764504398123ba2820c2e505c540fe237841f08d93b167628ec6a07b19b480e503b873a134281cc1cf186540de18482e298f31aac237841518f21c5c77a4eb980ce3ae281ac2ad0d9140ce2378c34a06319c4817c39d0b4940b65408f6b1fa240ae5478a911a8229d453d502985ee3b92702ca7b15152eb647b84e111f132866508bad1c09409e076809d1d2540964e39023933a26c2810c8a9091222aa597cee3165e3ad27fccff90d59407666c8d8f19de150c80e501f99b2363a80ec3931869406e2108ee717e211aa62fc6bb18be1c0474f50198b6e0e4c2d5501794d229ea80ac4e51869404e02e81451c793fce636842b1fe540462f0900f8bbe1b2a806c0591c79402e46688d4a0130bb4171500791ee139447c4dbd941e36f45084bd797ae2f3c7655005813a30ca5f3cefb17ce38b25e8cd8917a2370a801c6bb14ee35047b28a7f151e3f42800c95b1aae25727ffc66d061e1aea7feca331f0e28d27fdc95b190225727fcc3950b562f5c77d4fcf85163f3a5e5c5af179616927fbc4111d293fd6338839d19fe2f9c77d4ff3976e11aa762c7171d893fc6417882d1fdf026c0508c329fdb3a546184feb81de312a7f4ca0714353ae602b8eb89fcf286c5154fe5857a3a227f1c18d1d993f865dd8bb31cb13f7e66c85aa9fbb08646a64bbd9cfe2ef47414fdb8e5237827ecca6d1faf29fc5474fd5873a1aa27e9cc9718653f467b68e0b1a763cec6348d5f19553f3e14486c897732ee45e18e589f9b135461a4fcb91aa23aa7cdcf9b0d7938fe71f873b1cf13f261a68e869a331aa41ce85ab180e34647314fc789aa3bea7e2c6ad083e134c77f4be997e62fa477f4e559cbe1c7c72a4bbf9cfa2efc7634d798d6a331c66c83851af13f0e66c8c350a7a3b4a7e0c6a907de0e4c7314fbf85e239927dec6a70bae0d5435383870a223b727ddc2b9055a3a227dcc6ad08560e7433c8e2c9f6f0bf435c4ce18d4e0fbc1c08ce09f6b14146c64fb380fe02046174fb1814a028c3644ed99c2a1cc476c4faf889e11346184fad889611246184fab82f2376a7d4c34d18d53a2e74586fd1d193e9e5e48bd31cc53e96353838307de33827d1c6ab0a0a319472b4fa185663e6a7cfc38f1e29368e3558c651b45315662a86a69f3b02047c54f9b9d361bbc7444e45848e39127ccc15702b21b227cbc5170a0634c26f2c6bf05e203fc6f24f958a3a1ab27c9c6bf05da03f47324f9184ae09546174f8f80c23bca664ccc91f1b0acc35c4f8b8056035c7564f89877239827c3c2290bb21ad2640cc810a7e1ac27c2c6af088a14147364f8385661af411e8de89f0315bc0e686b09eff299c53e4f7d94ce29e2629ca5b146e314a7bdca1314493de64f58a049eef27ac4ff4c5793862762792ce3113593cb64cc89ac9c1b26644d94e0f9c1e383265bc8fd122132d647e891699633c8c4734f2b91a2239a797c8d111d9) (q (ReplayFast.packedGroup 6 0x53c0a58c32a33b22f475388bea0fb1ab447188ef20f93a9e35784a701f61ab26dacf1f1b69359e35f81db1acd3e064de8f81137d3aa675486eb1d4d3e1e7c386b0a337147c8305199a14a29fa803c225200d465e65b8e0e9b8b1ac4619802d1b89465679086aaa32700b40d85191919a365c46a90aea31f1ce43574c0f8d76150c84e8c0f1b1d4636417882d07fe0ff43654e979b6e3a5a8c5c6bd048a3e828c4cddf1a413c5e0598f16a30f1acc1628e74a1134224728ce510d51458e46b88eb22c5461684189b4a3070bac1228d670dee3c0a8c0c499093630c28bfccbf028a419a8bec6b51a3634842ec85891b113f5678c8fd51a2145ee62a80611da145e606a80d719b545de35b822d042a346a7dcc6ad0a4a3ee28bac6bf049e429a88ac2132229449665c8901122932ee5a58a689b871ad41c38dc299733d0465c4baf9e823d1c4788baf120a3d2c48c8f51197635bc8418f57136a43544e58f6513be44947e84e0f9e82383a8b9cf4119753d267a08f48a2e33d045d74f259e823c9263bcf4118ed370e35a86591b852cee72282b305552cde59b8b3b1c0d45be06382869dbb1a9c2eb83551db945b635f86590af639ca7ecc2c51b013d4e4ce89b722d63d344ef8f5313e63d5c50390d514363d948728fd91fa145ae4db905ea01724147178e39201545a635f84a50d0a19ac734516785f2043278fcf1f0d79459645484911155458e6cb8900a2c3298c534515f888a1aaa8aec2e91dc9456e292842b09a145665438a890c2244d281cc9bd137e31c481c515796362c5466d86b6a2ab11b4235911d1c4e39d28a9cef522a31c5c741514f974a2ea47e1514d8a061434365514ba27a31d28a4c6bb20a60af45accb591d41451e044808b1d5d451666c9119072a33ba6dacc651b69450e8219032a2830d7c8895053a0a61aea89fc6b3197e353a851c6bb018e428a89ec13902661b2289dc9bd1b9226fa74ac4291d2933ee35d82c919f544e635f85891cdd375e3538dd70e2a3e927a0c923220e24827b1cf631e8244dc4504f419e8222da89bc8a911561bc444c5135950e4264544513383b63f72898c3f907f630d2886d10d1afd2d860868b61021d44be086912d8de6042a895c39d1a3944a61ce904c99f71aec1848cfa9fcb093c7f24d0b9a161afa893c3b9077630c25a0c5a50e7e169a5a2cb4516922d04784512593e62a3c5038a7f143643948524ecb9d9641ec641cc830d61448e2c28cf0a24338dc50b4d3d8b7a34f288fcf191a3544761b186a8a237422c73a511999b230d42a185aea22f0d8473a511584361b226ebcdd70d4d444e2928c6c9baf0e0c1f78dd6a223044c3718114995323dc0a588f89e87147470a4f479e8e3d0c47b88f911de238c37c88e09aaf26f44df8e3b0aea1ac270fce1f0d753c6e78d8d5698bb31746ab4f6198ba3d8265cccb919513d8e7a088b89aaf355c7b14c9f9aae29ba6b6cd6d142628a2653cca71ff6327c4d3510f994e268a841cca7134135b66b69082991f28b4647510d9c4e1af2885c3b70d51442633e830f0d59441e35581550a261a9a882c3bd0d51440e35986bb0c0a180430d854903713e4658c8f90a203336c35b50b384ca09a485950ff84921ae280dd01b0d75412e0ec904a9f1f1ad417c8f8e9ebf1abc28f8f5e9feb3fd435650fd8482412a7dacfb50d5d3e2624d837f1f113e5e7cb86ae9f433e8435e50fb9c4e0aa2712c6bb0612389284cc29b213141ee83d86b49c7f38fc3584ed99db21aba87cc4990826112474a4e8b9d161ac27c1cf830d79321e62a8c869e673cfc79950f7a0661aaa7fecffd0d5943d632c8e68a1e719c473450f184a2094c6174e67893a399a877c6bf1b9a3992876c66d1ce543ae12786baa1d30acc74d50e784a24122872ca2b191d438e2be839919dd3e467c89048a1c315ec33885aaa1bf0d547908eaea1bb15ec35f50dba08630d286cd0671d1d435e20d8ff6a1ab3c6c7b04b43a186430436450cda19a38dc35a4b4196822d0c08850d38d4e017470c50d1942e2d2e8418a271ad936b64548dad11552d265a48b4f02212d165a28b4b022140ce2399032a19f128c2508c30a19b283c0fe8a10a1972c945918ff10d4e41ac35450c98a3a1aa2863ce530e6e3b5a7f3ca071fce323a862cd411af61aea860c9bd218226fa861c9bf137a074c35950c183aa1aca7bdcf7b200142fe35784450a3639b285ec9950abe264a85dc6af1c2a1c9473650b99df61cac77e50b78d760a3c05f8c5ea16b3f3c04c809f1b9d42ce6e78b47821a2d1c08950b18d5a238471c90af91d62402856c2f900c2045a7eccd571fb134365478e0a9b6736cc68686c89b8304d46e050ab83b60bc417150a988de107c23550a78d7e0c2407c8f0a9a3b1ab48268be71a3134ce69986aca00f00ac7575035856240d2717c9071c5e23844754d599ab21aa25d6cbad200e30d26c1ca87151237d46c1508ba1163472848cce92121371635882b31b89426614882990d7630cc3079098a14b355c53650a38d760afc78050a18d760afc74f509f8a3a38b284ec6bb1dde1cb47764c5580c631526e2cdc50d61426e05781351b71426661f8c34a12f151477850958a8a151c780509382aa0432847d08f0d5d42463368652a11f146c7c24c0d8d6e08640ef8d4c9d8f3b1c5df8c0d186937761f78ddc96b7) (ReplayFast.packedGroup 6 0xe148e54bcf8d5a0e542db8bcf1df549a65e88ec71b11499e50b8c8ea44b147c9125265a21e26d25eacbd51ab1486e90d913aa4c31ab420f84d324c131b628d844f06be31b27f6cfaf1fd932ae62386ca98d331a465552638d5e125428d8e569977286c8728cbaa4c335a43908fc4a16342c4814525f905e44c4416525d88f211ec3654e5f8d522ed472f4d4b9e5e40a27dfcfbf0e16352a92dc5071ebd49666508f36a4af272c8db525593f63dda6a5c1db1a953c764da89cb23663d5c78e4fb1905e3ec44164f1d936246dc9008a071e39494e8cb905aa413298c7be4f2f919a23547979208a4a3282450d4c499bf63122738c6771ce1493e70691b913523cb2853c23f05da429a926c8cd1e4e465c8d690849da71c74769517fa2fe050c8335001915240044554f5586ba119a653c1e5209146ae8828ea723553d267a48ca6a2e345c46534f4b9e923d2a659d1711e9534ee69d8cb298d334ec63451b3a3663d52707d1b313e946de8d989f29ec73d8c8db5173923645ca8dac8b52369491692286aca2fb35cc8be4cd59b6e33527a1cf430d5d48fe91f86b698ff31fc35b5133a2661ada8ead1d50d5d47168e286a6a00f401c358514f9756453a5bcd1330d6d3f967f286bc9fb33f6435e4f91962a3e428d4cf1f0bd5435e22190d6a09709048254c899a063222645d08b1915487e90f91a8969f2d3c5bc5163a2c646a265dd0a5142e32ea65bccb71c1d492e5a58f79142d49262f9901ea48f1ab4251839b0a3634ca922c8e320fa458c8fbc919122a45cc8fb52438852427a920c0ff00b2043290bc82f105a485c7f8523f83b608646a6523d80b2424a8f9d19123e548ee5039056a007400c544509f8d5a0e7484f523985da399291bca1b13f6281a91ac1871d9948ce28e904ca10b421470751e1a3c22a1a918c6091511415e86a8a1b20ad48be4808cb4a43f487c8b1522d9696285c915c9fb140532e66b88cee98ff076c63f4f299e5232e25d8cbb11861371e10c8cc51a992f3e5e7907a9dab0e4c76a519d8d5237748ce8dc6a1c7386c87152298a4e39c2913cd991e5d32de6588d97196d48961af8462a4470e646ac4ffd8d5a19e41ce852508563ff2910cbdf17fa449a8dcc9c9237147561da91d4a43f48644804e5f86ba397a8fec82f105a47f47f84cbb997646f27a1d1271e853e261cb8f88a26b44d45d7521d8cb21afa90dcc432071486671c88e2a427484c7074e01950e2a246bd829b0532380290bcc452261485664f8a7ea42747c465b5211932a1ac435989a91c76473a907c6112131483641780a51059432686491051c29482e35c82f305163a92904d1a91b2e2402903cc431865326e356815719353c7650d89ef21ca280c62e90d11e39481648c9172a40722cc8da5201938e46e28ffc05d197d47f66219130a3f703f407f8c2ea3f3235c5d751f7a10632e48d251e1a3c22a228facd9911ad47ce81491a4a3e336647954d5f937a26fc6ab85710d9539067208d5ea3df267c4d851ed940647ae4e391b913dd47a64de81cf137d436e7f990daa3cf3d046228baca353235c47090b111d646a28f2ca0321a1478e892899ca053245465c51159b32235c4755057a1ca3d948528a7f151e382c82b4c85a23a321286cc6b121b2445481450d9a1b21ac2812d0252371436e80d90da9faf3d948528fd71fa1478614c829b1865401674980972009477e1dc8f9ea3bb0e4c677515d82a608ac8ae51db8cbe197436551d982a23a4a8ebcc3107323e228eac51f1c521cd47294c57a03a40645d291c09e4b3c9463b8c5723a738ec4c951d19f861c746bc4ee584423b928e7cf2d18ad47361ae901ca39716dc83d4e678d7e196473351c98bbe350a8c1c6bf03b6460a8e3c6631cd53b060598ec0a38b0d3c1f88f0e9d533aa435c51c39e3238aa8e0cc7b186a0d746f851bf8a86363a79acddd1e1d41b62db906ca04b26a435986b1132a38ec8124e09876a1aa2649cb4d186539c62f08e709ff704cc6f5500188fa120c61a4f4191ee467c47c519d8e3e397a8b0c1570266316c6b88dea976b2ed45e084669f7f1afc0ed8fbea0830c0482050038c1218343654f53873a19e45a04c4f85ce313a79dcf3b1abd469e35f82e506023c1a8d2d1a5234e3d4a78ed1a7193e3c7480191609ca34694728919d1e8240047fd8c931c123cd45124bafa34a469c5d751bda34e3c7282cd1a720b1416e8d391a520b541a68ce8e5120d146ee8d390029fa3469c7e84c57a34a315a718d19d1ca23d047184f299ca246747944f55a34a3d526b7d1a51add3cc68d28e51233a3d047984f259ca246747924cb19ca246746584f279ca246747934cad9ca232b2842ce51233a421264ece51233a3272652ce51194932867288ca09b3346746cc4f23a33a39447914ca3a33a328a82ad19d20aa232c46f4d3ba34e34ea6afd1a71abd46e68d289dca36f467446451b5a33a231a8d9d1a513bd3c0e35f8f030dee39928d8c3b51bba0f4286cd11521b13f362698fcca35f02e47604c77a33a469472889a918ed415e8d38f3d20ad46b66cb88e0a35703e47ca8e14a30346047da51a9920623347954cb5996a32e28b3c0b322cd2de65bc8b5f1865469e8d386bb15aa19ec56b51a795aa442456b51a58d6e274c8d289d30afe27528d2c6b503be27528d1c8f11c5d46861da86a8a33f)))) (q (q (ReplayFast.packedGroup 6 0x4ac454b8e37119a464493a913d2052376c4ce8b6302f245ac4db89e5236e3d349468a071ade29d47ae8a1b22de43548728303214a40d47d891bd02a229a40858b4b18aa285c50189ef249e465c79590691012142c2eb8355229e46c65f591b09b872a1c4c9890d19420b146bf8887250a3cfc7b188db20fa481484188e320aa3d1c65980d520ea2a5c51186b70d6215ec71b89fb19021aec53b9269018e2d8c62f8fb30606314c7d889e5251a49146e192b698930d4c6248e869f131afc338857b22da3e2495783bb19d12db684592690d7e19c48b785f5024604848b68db8a4d31aec0638e9c9d8b1aa493c86ad1d8a1afc33884a522da3c7c162857b0cb235fc06a8e891b6e14747fa909f255e4b045ef86b9224e1a9c7d0826717fe4afc9344ec59d8a1aa269ac26b1d113b1635c86ad073a147435b92790d7e19c4252857b058a360406a92c10d4e3b140bb8f83043a3ecc35d8d1b24863ea2762c6b924f21afc356851d25821a9c252839d1d8a08f469a86ba9d8b0b1495886b91d8a49e435f86ad0ce2129428e839d1df63fd42bd8e8904ce09b413592bf1c562d947d28059167e043c8498d3116da427c62d924317b23a745de901e96db449c5fd8b411b1e2db484b8cd89f533c6495d8c6b99e2449a84bcc3f233d407e845901e9d8b1ae4356839d0a3a1adc93c86bf0ce212942bd8c81058a360406a92c10d4e3b140bb8fa11f0608747d98f1f0d76346c84b9243224e4aea762d2790d7e1ab428e86b9058a360496086a701ae0e742528ff50ce215ec64086b11d8a3c7c11e8e450d7630e484b92431862449c6358fa92576445a762c2c51b02035493c86bf0d5a19c4252851d073a3bec7fa857b1d124ac4133826d04d64afc16292b10d6e32047158b651f663e947248059167e3b145df810f180a405288bccd9222e4b0e8458d8ea583142c1da8d30a57f1ab42528671213e316c2bd8f1920624a4c8458e9ca57b15cc74052bb9e323472934c6b7190238ac5b281eb1f6649a295cc03303854ade40490689dd7422c67d4e058d7629dc6a08e04a2332ef4741911917e22fbc2438e1b1dd61b2a95acc651b014ace6328fd8a56336dc7444ed39af2336476952af892a14747d151d7999a475a956c4950a3a395a749c0d71d2532ee70789ef1e9a46cc7ac8a071406435465d4ec59d8a1ac2955c50521254aa60a6814918654a9e2438e1aa54b36bc66c52a3910e4a12950ca971c1549e693c86a89b5f36bc6f04efd9df23bf439b86aca53f30bc6b8929981fe3c4a93cc2c524f24a6435386b9253a1adc5b2824503ce3e9294ec2ed048a0ed42858f031cca1ab428e929ca203035c06a9100a53b4a6c6328d7ea5373a9c72b52998d6e1ae4122929903ce07947d25293873a19e42d2851d17ce490c9499144a51f08bc68d52998d720bb4122927917b638ac7818e6519be3c643568ea70a3a0e745f38efb16824a6492185430a8a4a3a94cc2c5048a38ac3568f19073a2d04845909f18b63a741338e88a52f3f848278e86a52b433c7a152938d620d4c5dc904d1c7e2fec89352918b561ac435b8d1d17ce441466c8d4d06a62ee41118e80a51f449c8268fa718692d1602e8b44a51b2a5c8d290292322221c942528ba50a236483e919123ed397688e8e5ca513441c2858eb4a50f422c6314e078d5a0c240638e069f2b3a9c07c8f951db12dc68348f2a96db2db45b88dcaa15f23548579028a2bb0adc8ae52859e66391c9015279a4f21ada941cce9212d49fe93f86baa503054408b527f817a0a3c62f5277826a49da93ec41d1fed49ee6328d7e9f4b0b1483a8e931afd48c69188a86a4f349e412286b8a4f31aa493c86a70a160b146bf8c6522f238246988e890d72147435680f90d4e142c8e28db72316402413386b11ffe38942eb83550af6356c7d28beb07ba446259dc17716763a4e06a8c2ea4ef02d46dc5279a4f21ac416292770d7149be356839d0a3a34727cec0351f3949de12286fd0556035c06a817724ed49e6162927905ae45e46bf52798af632041628e2b1e321aa493c926f048a1ae2937d26f0c6638ac116822f0af60b146bf8e8920ea035435c80f919020bb482082b1055a09b481a913d1f32054408b805900ba418c61785d902e63a4c6a652798d5a19c4252839d0a3a2f9c80c8c071a3a30d48828353177235340d285d91d0236dc35c9273848a3a22749c0851d2603ac0768c32a4df38ac354926f01f208b411782c50d720bb49394c49891e36bc5e08bc51c36312293bcfb319b949d615882ad04da44f46dc52739afe3a2463282b1055a09b489e8db924e312742828ed6a4df091435c4ed79dae1c9c7365073920245ca91dcf57236e48ea7b5cf2b22c640a488789b5139646dc5038a1b21ca429482c8a7f14d23dac5a58f6d142e34ec5018f3b13de382c9008a8f136247844cf9073232d490e356867924853b6e353835107e23b6a773c39d1df5389e71386bc9793272c8d94effa32e38e49264cb1a49a32c471c91969c5b38b477f8bc91dcd49b681c8c4122752d0e81c9013168549ae66c84811c352fa62528e72a0871afc24b916c9dcf3b9c8218be918692eb65d68c3f1e8149a672492689b87175c6e14cbd8d0614247364ee585ee3b926b4c3911ad134ee69d8cbca4c31ab428d849524c142ae07c90aaa43332d490c8f28a397) (q (ReplayFast.packedGroup 6 0x3372945c8e30d5a32bc7b18505119a42249455005a00a462c35c4bd98d5a433c84f4f358d4e0ed42858beb1e69401616286b9200a1a9c94e81e503ce3e92802c6b9058a4ac4802927b05da2f640f281e71f49309627991f9a486449a5ecc6b11c562f6c7818e651e32337c3568ea7213e14741ce8be725764a442d583b9077613b429d8cd918622f645de50058d72377c93c82c5253a0bb43538f031cca38ac35680ff1e3241441ce8b411fc63e9267cccf901be401279ac6a70a163cd295bce931fb12d8e6e08b4518652cee61b8d389fd719b46f64e5980ba483a78bc0f51e2d396e72d87271cb12d966178ddb1e2d43d635f8e4d0bd2179c8938da4a4f30b1493c918fa56a1ae2879c6bf094a43ca5b3cdc1013e44f25c4c123024236e293cc6a924f22e243538d9f0d7d403e5438a89218a182480790189d8b422c5a051f3a1123cfc7b188db119a23544788e2f20aa3d1c48692051e921a9c71b89fb15821afc68f92c1132a147484188e323e52e265c48ec524f21afc2bd82c516ce19b48c790f50d7205f437e817716ca3c7c124826104ba098c6f68ea724ee36e409b8dc1197e3fac59d4b6597123e8435c4b3b858a3a9c6dc8dc100662cec02c810d02a61adc7539277026e32fc09c8d9b045a08bc5b64b3b985e3e7435b52539eae3cac86a92529a2b04d468a4ee99b1e3bb47748c111c35463e35f866d058a463c35b821d1f3a1ae40be86fd1f422cec78f824904c20974131807f22da2d9468d8d4d045e2cfc59a8b6124ee36e40868137027237040a98cbf1fd61b22733cc751cfd2d9e35d8b67047a1ae25b3cb890d721bf41628e889cd3288c8448eda9a2b04dc6e24c9b826e36e27fdc1571ff539ee2ea8e7a98bf1aec62f8c9b1f9d353e8458d4e9a3f1a9c1aa85d70a1615ec6ad8d1f25820f741ec859319dd36be2d88cd906a636ba87ac6bf093a43d28f6cb4b23da285a76dcd97119a3cfc7b188d911de241490290830d76350453b8ca31e8a32cc54b8887250a46448149057933a45ac4db91b71e9a281c8d98f5d20ad2f161458289051e3f3c89e8f9902160174813d027186544b68969092a47735bc91d50a1860642825c4cb8924f22f1476d86a8978b1ac45c486a70bae142c1aa92790d7e15ec64082c525623a045f58de118322f1466c8e7b1bba1aa276dc6b10d4e0d542eb850b0d7e15ec6ad83b51db60fcc1fa86b9047a1aec33692c10a460f741ec901d19de2fac2da86150c261b2a6eec6b10d4e0d546ad83f307ea377468a8c031b1d39ee34186571cf52e263548a230d6e264c76292790d7e15ec71b89fb158220746508f3f1ec641545c48e691e3e2d9c733906f119a238c6cb88d91e8a24344778cb3120a48148418a970d7208f4124825d14ea3ecc5328a87203e221c4f2928523e539a65c4881d19423cfc7b1899324f21afc73488e30d72221c94288db20fa2434902908324e20b146bf80d516ca243483a8a230d6e3b1493c86bf0af627ec5608b63256e08bc4f281eb1c552d9635b822d22ee38ac5b28fb296db1b2489e8151022139a65c4881d14463b1493c86bf0af60b1425286710a3a43247349177203e3edc32b89e50d722994443890d1b4a4b041dc83bb101234dc54b8e890d760ac4133826d16da47e48188c251ce12e2640e8ca11e7e3d8c82a8a230d6e264c7628e3713f649e456086bf058a463c54b8b891e3e2d9c8fb8b671e3e2a5c79f8f6320aa288c35b86bf0af638dc4fd8ac1058a19c487f916d1ce63ecc4668fb71b2e236435c8a65121a360411e825d04c6035c7498a75150e314c6ed888700b227940879285135204dc09a88d520722eba8fbc8e30d72360411e824904ba035c35d8a751f6629945438c53121a221c33689e5250a45b446d907d23223d1c8fb4b89a4f21afc34286831d8a463c40e8ca11e7e3d8c35b89930d622b0464082c5256235fc744890d01aa221c94288db171249e435f890d132620746508f3f1ec60b146bf8887250a236c83a8e891d8a463c51186b70af627ec5608f19045a08bc6e1881d19423cfc7b192790d7e0b146bf8887250a236c48690751d122a5c3428683231e41542bd8e3713f62b041ce903121c2422c2da85b90d7234d4133826d24d226a45b68a751f12311c93a8fab13c9311e15882ad1b66099c5438a6513261ac4466913d24ea23540918baf1a0a357c62390349b87238c83e920521061ae41588267055a29946e1866d16c645b42f385e9224e147c7d14b899c562d940f58fa51f66279461c8b3f166a45dc68d8b89212e2e244f28887121a49e435f8a970d0a1a0c8c78a230d6e147496088090d7209ac133826d14ca47e47c4810f24ea046c0908c50a12f238c83e920521061ae413382ad14ca425c33692b70a0a19648b692a522f9425e35b86bb229e370a8fbcf4b23ed407e0f58fdca54b33a42da85b1069a2fac95252b7858a3a241338a8714ca24344c98ca11e7e3d8c82a8887250a236c7a38cb320ea288c35b8ec524f21afc2bd8e3713f62b049468b6314ea453e186815918a147e654382ad0d7e19c46508f3f1ec64a1446d905513261ac42bd8e3713f62b0416286bb14ee031c5b68c5f1b1e0c0c18685b5206a3ec46d989a9188e41a46af91f896c73a241338a87055a0ac46d98a6504da09ac4c98ca11e7e3d8c82a8887250a236c7a38cb30d62) (ReplayFast.packedGroup 6 0x1ac476e83550bae0e0c5f58de11e1e2f046058c350a7a3a042b686a70d62175c354857b1bb92ef686286bf21123cfc7b19055152e288c39c86850d062b042bd8e2b0d523c645de8f1f0d724acc7ec8247047a092406b8e931f661aec53a890d110e3f746a6866d250a279410e8a65203239cc8b688db0d62264c7db8655119a016446a926f0d7e1ce4336916d00b2299471b89fb152e288c56092311b2e376c6e98eb924ee35c481c9123224e26a493e9134a46319b43568c25073a448a937cf971abe49bc71b89fb1b2e374c6b88cef1352386c9188bae977b431435f8e2b1e321aa42bd90891e7e3d8c82a8a9714461ce43428683158249e4162927b200a35fc48680d5110e4a1446d8f470d7229947d086b1132632cc5de8f97254a17646a68fb31fc6439c35d866d0b5e162c6d890411ce54a9686286bf0d520b1493d8bbd1f2e1ae47d089930d6229946bf80d520ea401471b8e2b045e08b478c857b2112288c39c86850d062b0493c92a50c6e41249498d2113ca314c7d98fe321ce33b42d783990b22386c674834d1d0215cc60b8c13183240745f18d529a4315ec162927b1f2e3cfc7b19055110e4a1446d8f47121a32cc69082c51d120ac41568505227a4032690c51f1a6141261628d7f1f42264c06a927b0d521aec8248d411f4a3ecc6908fdd13ca29dc8448f3f1ec64154443928511b63d1c4868cb31c563c6435489fb152e288c39c84e9251640c41ce805921162cdc95d4d218a3e34c2952d0c50d7e1aa41628bbd211235fc35c8fa113263a2415882ad14ca035483a90051c5608bc1168f190af6288c39c86850d062b0493c92a50cda4a4c739916d227a34844f28c530b2a49047d94d21921a3cfc7b182c5110e4a1446d857b0cda49ec7cb90551e8e32cc806851f1a614a965de90c50d7e0b1493d86a9254a431435f82c51afe035493c86bb20923ecc35c8fa114ca24348028e2b045e1ce428584e910123482952c51f1a612f8e5f18e86a083221c7f1904119da16bc1cc92a4a4833f8c2d7500d910e41d454b9279220e41047d28ddb2019410671b89fb1fc6439c7a985af14ea4a2c9188e1a9d3f19646bc4bbda18a1afc8448f3f1ec641541628887250a236c7a3890d0d723e844c98cb30d623a2415882ad14ca41d4802927b1c6e38ac117822d1e32207435489fb0af62a5c51187390d0a1a0c5609279220a0ee427783b5077613b47ee880913ca2ef467486bb14ee41246a08fa51d3e40c41ce90e1211636bc7fa8ddb214604a47894bbd8d520ed440491050d620b1474482b1055a41d493d8e2b1e321afc2bd92791a4219b49498e7322da3edc89e8bbd187a3f8c89385af24fa36ba5decfa51bb63c4c63a8d71177a448c80e8eeba4fa449a690cfdd13ca422479f8f6320aa0b14443928511b63d1c4c98cb31d120ac41568e371c563c6440e89fb0d7e15ec54b8a23158249e435d8a77209235047d28e9f0d521afc3389031073a39cc84590e10b1e016459b92909d3f1ab492280c720d23ec414583031d3d2cde6e9812921453bd68a68ef49b5f16d46d751b18a0a0e1c1aa91b099f747ec91c4cf99fc63b340c38b411ae20e7467c8deaa18b4314354506d8cf241b2802cdb71d11431686282450d71431686286a7076a142c80286410c721ce493c82c524f63a246bf8e571b6e45e4639851d0d5a33ec353850b076a471435c8fa11c4a1ac267dc6bb19f6329c18480c71e323e9459b8d209c4b3b741aa838317d646fa862d0c5048a1ae2862d0c5200a18cc32086390c7e1a143419279058a49ec7448d7f1f2e36dc06a91791c563c64116822f2032389480282c51afe45e4715822f045a3c647448db7218a49ec7cb86410c7218fc39c86850d0649e4883850509d23bac35c8fa1055a0ac4176904105da0b146bf91791d1236dc83a9279194e3e948fd9241206e09a495f5041a52603e48208d1d16da01647d28fe3206233b48b08ee89c4b34c4639851d0d5a33ec35c8fa1055a0ac43588e250d5a0b146bf80d520ea3a2465383091f4a04047108e0704ca458a712ce251fc63e947d981011a3a040402c8f1305da44f40a88d71022e16ac68185b12231389680c8d8f1dd216d42d88daf17c644628b1cd7122de422c6764cfb8d5a1aec67d8ca721163e942d281011ae2381a949d2930d59347682090349dd70b146bf917901aa41d435d8ca71f4a3ecc8fd8f131ae22d047758d1ca18b431412286b8a18b441491f89e5121a13b427a84ef200a190431c863f0e721a143418a2324f20b147448d7f1b6e03548bc8e710412353435889931e3208bc40e82210d72299486283531bc2123c827848b1c3635c41ce8d8f0d5a3f8c7d281011e2543161628e89055a0ed440490891e7e3d8c82a8d7f110e4a1446d8f47196640648bc8e3713f62a5c93c90c522c640641628d7f22f203547448db720ea329c7d28e25237e3fd4184810120113896712839d2062438484585b51b5e33ec7fa4e258d5a0c240808e2504ca38828b1c6bb14ea46fc7fa8d9701f241047d8906911ae23c471792052106458c1ce842322463fdc893516391c6458c814899d22d626dc8db8f4d140e35bc7ae8a1b21aa43947b290a514fe2a3c7058d7d18d239046468a8b14f629a45a58a17140627bc92791971e5631e44665005a00a091435c51bf99b246fc61a4e719f3a))) (q (q (ReplayFast.packedGroup 6 0x286c86a90e5214a46f45348b4b142e280c4f7924f232e3cac834882f105a432c1fc80a107f647848df916f251530962f485e7224e49ec28f8d30a443431491086be99571aa486286bf177a162483a82c51afe03545e3866d0e7239cc32a916d0d723e844c986b11d120ac41568a65198a2794443890d24f62a5c51186850d062b049108cab220a45dc6124cab9f2e357c4d4851f2582202440e8cbaa4431ce47dc4cbb9b2e27ec71b8caf1ec6415446688d91e8e32cc844928511aa23c4717920521063d3c6b78f5721aa0b144da89cb236e281c50d90e5214a46f45348b4b142e280c4f79201136226748148f2f20d220bc41690cb07f202841fd91e1237e2ebc8b7cc4314ea3fc48a78dcf03123ec4181916e984b431435f8bbd058a1ce45e386b91f42264c358900524f6162451186850d0613b4612881d0d7e1624162927b20ea35fc06a866d1dd645b46cb890d110e32bc7b188cd11b20ed44049089250a23544788e2f240a420c82a8f471966299471b8cc513ca27ec54b8ac119761afc83a82c51afe0354336916d1b2e0ed440485891ce619547db8e890d720ac41568a651c6e33144f289fb110e243493d8a97158249e44d49221073a0ac41568a87151209a414b86110c122e247cc8daf18a233bc81a85df195548867878a75229e48846818e95224e30f42a28fa51bb62cd48214cbba0d2238c7978f2b2052465c4ce924f22d626dc65d4eeb905e20b41eb83d307f640746788eea9e1f32bc7b188cd11b2422494288d511e238bc902908320aa3d1c65991a5175e40a46af8f2f20d220bc1fe882c984b13b427787390d0a1a0c61285451e1d2f1e3548bc71f421ae2694c589058a34a41ce8f19206239746a74d299a363ecc5b48e76978f29dc35d90c50d7e0b146bf8887195e3d8c82a9075177a035471b8cc513ca27ec4868e89200a49ec2c48a9714461ce4342868315821ac44c98bc71a5218dc31786b9055a0ac46a08bcf229e42845328db31f6620745b48ca124d2428c942826504d2236c7a38cb3248a4abc5c4524591c6491483e928b20d24814404908306aa175c9468beb23622e946bc4db394ca0b1474482ad0d76453c1588d41132629dc6bf8887195e3d8c82a8e3713ca27ec486927b152e288c8bb8db322fa0ab435d914f056242846a08a77110e32bc7b19055121a0b1493d92af0a3a233496088d910123d1c8448cb3250a23544788e2f240a420c8d290291e5e2074834517d91c63d14659928b0a3e34c25e7c6b120ea0b146bf80d5198a221c93d8589152e1ab484f92af0a3a2f7c4668ff5179e45f429d853d235230d42f683531ee6322478e4bc5851a09941348bc49e3b11cc743517d932624346578f6320aa23647a38cb3058a49ec7cb86b11c6e27944fd858914461ab4470909f0a3a0e744778c5b1fea2f3c95d913b21124a1446a900b11d648148418f4f22fa3ecc5b48e9d1352461c73b8b771e3a00cc7a091e2a2fb1ac4724917d1c3633641a992bc9a53431435f82c524f62f1c7cb8d7f110e41d45de80d5198a279448685890d7234a435d8d4113261ac453b8caf1ec6415471b89fb0d7e2a5c51187390d0a1a0c5608505119a422446c8a65250a3d1c46a8cb311e238bc94592050ce2420c73986551abe3d3c6b78f5721aa46ec85290e51436281c8db89cb135226d2694c51f1a614886158916d1ce63edc9058ea5206a0a340a88bc4978f1ac435d90c50d7e41d45de82c51afe0354662890d1d12401493d8589152e288c39c86850d062b0488284ef076a13b48bb8809178e18dc31786b914ca488435d86b91a820ac41568a65110e32bc7b183b51012422494288db14ee41541628589187a2da48938bdf19fe453c6d992692146099414582691f6234a440e90689a53264c7a38cb30d6238dc4f289fb11ae49141ce8b8909a2472c269913b1a5148867d28b3f166a48848a7881d055a0ac48508db30d7635044c98887195e3d8c82a9089250a236c7a38cb314ee38dc4f289fb2502264c4438caf1ec64154844928511b63d1c65986b11c6e279478c83d71c9226a4417906911ae23c47178baf240a26f44df90830aee46948148f2f18f235e2940d06925024912910ccff24423c3a5e3d17714461ae440e82c50d7e162474490751afe035453286bb1a820ac41568993121a221c6578f6320aa422494288db1e8e32cc3588a771c6e33144f289fb152e2b045e3908b16d206247d28b3f166a3c3c8a79043248a41a47f88fb1060649fa5e3c6bb1a8232bc7b1905521124a1446d8f47196629dc71b89fb15821afc788916d119a23544788e2f240a420c8d290291e5e41a4417882d21960f5c1e98bc707f602846e78c07186a49a47fa50a18d76031c417882d21963ec40508dcf21414a061ce82b10d762d048459269214609941348fcf02424a02694c9a9175d410e35f8671208639cc6c78fb70b7244f45b6828b06063412787c6ad1fea19c46d78d8e977b431435f87390d0a1a0c5de8f0f1a521aa478f9089152e49e435c92b3047a1c2453a8887250a347c35386bf1c123e5c28591c5144615ec3368a6522da39cc86f89e523e5347e35886bf1a3e15ec8764d299e1e1aec11e86b8a3e71afc32a86a725821474356900f23e5437e35385990b2e085c86f8d289e1f2ef43538e090a16431435f8683058a49ec80286b91f42) (ReplayFast.packedGroup 6 0x45e43548c651d1a3a9c35c8245177a338c93882ed1cc9463e35882b3231e37dc0d98e2299c7338c16286b9048a1adc95891791c5608bc1168f1918ca035406b8e8d1d4e49e417690091cca337c2528645095a12bc35690370d764a7c618834d252e39fa671c2c50d72091435b92b122f238ac117822d1e321aa463280d501ae3a347539279220e141417690091cca337c2528645095a12bc32190190d5a40dc93b86bb253e30c41a68ce31f663f8c91a8b63187e46fc94b8e8717ca2fc47764ce38d6e45e42828e8d0d72091475382ed1cca129435686a90c8a40dc35d84af095a035c06a900919be38ac78c929f18620d3480c82c5256208bc1168c6524f2338c2d9929720663a1a5b7cbc71b713a566748e949d1b1ae41628e8d1b01366e6cd8b6f1ce9368e0c482869d1b1adc35c92b3177a49e47468da322f2441c28286a70d5238ac11782ed235649e45de86b90d6e4acc74685050d52368c353917919560bb4715822f045a3c648838245058a4ac493d863b1f2a49e45de86b90d5232ac1dd83b9247a358a7caced91f2a369463990090d5a0c0474482ad056234745b6913d00b233e4749527b858a1ae412286b725622ef46d186a724f24acc74685050d5245e4655857b05da38ac117822d1e32140c286910701aa035c93d82c50d72091435b92b1177a368c353927925663a343549179195615ec7158f1901aa035c88283bb077248f435d866d2122338c94f858f224e1adc5de8da30d4e45e48828d4d0446035c06a8cdd0d521c9c16286b9048a4ac493c92b31d1a1414655857b05da38ac78c910725261adc06b8bbd1b461a9c06a910519ba1aa439392790d7245e4655857b05da38ac78c82451f223a4c8fd8f13201240dc6b88cdf25214a4e35d866d252649f480e80f924ee30fc1a98b631d022ee46b89299167d49ee76c8f951b4a148c93d90090d5a194c80c90370caa1aec94f9297189246fc93e8ecd1f663a4c02c8e4b1e2546ae35882b32356313c8ff4e4b823e0442766cecd1fc6392c774839917ca3f24618529785da09146818c751d8604cc68e4ce399de16bc6b88fe325323a4a91ec6a90e4e44145de8da30d4e49e435c8505195615ec176917901ae09149598f911d2647ec789923d206e35c46818ff519c64a5c66c4b3fa46a3a4a746ced70d5147e68458e74a3ff1ac471192a91b7238f405a91fe9b4738246d1527b81ae03547108da51ffe1ab2655c2ed048a035c8bc8cab24f639947818c3d0d7647e47ca4cab848a035c8bc8cfa9a2303e44704d5b9ade3d5a8f9c2af0392388a739c4e3186939c630b914ca18b2c5c58d90c4a55307140e592a8a53f30f46788fb3253d46ae07e91ab1ce1463e7d98e70a09b413468c50c584b63e925e3cdc103a244f273dc50d1cf545fe2dc8d8ea2cb3ecc6a64bbd977a1ada810d02122ca30d291ec50b247a1a9a954d2a922fd300e8458dcaa4f71afc7c88cfa977b2ef493d8f1f18062f1c84490c50d7e162454b8a230e721a1434182c50cda1ae4532918f1ce645b47ec823d0492035c53a8cc5110e279494286a90d7e19b4353850b076a3e5c8e291f2a4f72f1c353850b218a1afc3428683058a49ec80286b91f421ac41aa8beb1b5e356c3544c03978e1a9c28590c50d7e1a1434182c50d761ae4959823d1f064014358835517d636bc3548d5b8d4e1ac42eb83552582356c79a83dd07b2300c6884bc78d522ef45e38b6b1e3e431435f8589152e288c39c8ac124f232ac7468cab177a2f1c5b58f1f218a1afc2c48a9714461ce456086b91fb208f412480d71d2629d47d98cc5121a221c59f8b3522ee27ec4f28caf1c6e19b47b18a6522da39cc82a88cd1f6e23647a38fb91b2e469486286bf0d061a1439c8bbd178e32ac35c8f1f04923f6406b866d22da16247398fb716d63a4c59f8ac114462a5c959823d110e33144f28a65119a19547dc9277195e3d8c82a88d91e8e38dc4fd8fb322ee2cd44868a750a3a26a4960880921124a1446a88f11c5e48147a48f0f150e37d412f8b89021a043c0a9811b18a244f2787cf0f132638ec10e8f511ade20747ab90d51eca3f445478a7f214a439450d8a07236e272c4da910f20523cbc83490cb1dd632fc6944f0f9b2e207478751a591c623bc48292051e9230948c890291b06443c8d289931c763d3c6b78f5721aa3d947e88a8f14fe42948728a1b140e46dc4e589a913693a3635889951c7608747ce88871d1a32bc40e8f631942415494288db0d7208f412487091c8a29d47d98cc31c462cfc59a890d22ee27944fd81c51c6e19b44d48a6522da39cc4668fb71e8223545d78fb91b072a1c544825f053218440868b61021e054c09b8dc11b064264019822f0b6e4b0c8c34c25a1124a12655c6bb178e08f435c512da20e44b25e3c6a9218a1afc5e38cab177a0b146bf80d5184a41d41038fb316d203a48c35075858a49ec86286bf1afe41d45de80d5198a2f1c39c86b91f421ac44c98cab244217a42f391271f2e18bc74482b1055a2994443890d0b122a5c51186850d062b04274881d195e3d8c28288cd11b2142c4049089250a23544788e2f240a420c82a8f471966365c3368e3713ca27ec162916b0cda27941ce89a91976355c6af8e1b1b1e43842f98f1909a2392426f8bd7227545ae4719191205226748b589b7236e3d345038d6f1eba)) (q (ReplayFast.packedGroup 6 0x2994754828b1f9e2e5410a90b516721aec16290e716d239dc40e81c71942264c76d4b399f6630bc76f805916723aec1468289178e2dec0e88f091b9d3aee75d85b91ff600cc0728b4f1bd53fee6c7908b03854a3689f8d9720de2ef48bc86bf1b4a238c4668887195e3d8c46c88ef120a328c7a2890d240a3d2406b8f990d721aec11e8e3713f63c5c6a08a7715820acc4c99083144638ac66289e514ca42249464d71a0de2ef428f8ed89db71aec4fd904b13ca288c76d4f998d723b948378bbd22f21afc89f8da50d7608f4063914f058a3c641168f991d4e317c88483031f9e49a484581b303122d046b88ffb0d9240d462580ef1b82332c0708e989f3341bc5de851f1db13f3e144828d051e3f3c89e8f9902a2404c8134ee58562054c772513fa0de45e435f8bbd1b4a1ab2837c6a9103a2ef48378f1f22f21ae411e86bb1c9a1ab46cb88e3119a0ed440490891e7e3d8c46c88ef120a328c7a286a7121a48147a48a2307720eec53a824715821afc89f8033006a376c4fd8e370af619b47f58a651cd613c42758d391f6e364c2a285b70b66163c2ca8ef11936279454b8887250a4644814910f20ae26544c990bd1c7615744d48f4f17d635bc92f8f5720d243547b5513fa27e2ef48378f1f22f21ae411e86bb1c9a1ab447183b50d4e243451183b9077629d48828ac10d7e15ec3368feb14ca39ac7538d391f6e364c2db859513ca326c54b920f043a346a907cd97119a422479f8f6311b223bc4828ca31e8a48147a489932106415c81492a32321326e5438a8904be326c907513f977a41bc78f91790d7208f435d8e4d0d5a365c47188cd076a20248448f3f1ec62364477890519463d14353890d240a3d2451183b907762b0435f8f19045a27ec71b857b0cda3fac80c8a651cd63a9c27884eb1a723edc8918d9307a6165441789e525464644814910f227e08f435d8a87151239646c1513fa27e06cc4de89a91e9e26d46b78a971eae435482d9197110e2dc289fcf1f22f21afc2bd8bbd0d7208f435d866d1cd6364c2ca89e50a8a163c7788ea71c9a1ab47db927714ca29d45608a9720ae26544c990bd0aba44fc09b8e66a0df41bc3544bff97fe39f2837d06f1fb21ae2837c3b50d4e0ee41dd91790d7e1ae45de927920de1ac4159821d1c462cc40e291f31d4e12942568d390d5a41e461e8dc11d26016471e815102a6451c8338ce90cda364c73585b91f6e3c4c6ec51f3a0de1ac493c83b50d4e1ae4159821d23e631941dc83bb220a45e45de8ed7220e38bc7f586bb229e3aa4145919321a6025c86c4e2f977a319435c906f0d620acc93c83b50d4e08745988e23038a3d0448688cd21123cfc7b188d9110e4a1446a88f11c5e48144ca908319463d1c7a480d501ae288c393910522f22b0435f86ad11c243d447586bb14ee15ec4808d41256640a471a8a6513ca2a5c82b4f1380ce3c22833c6ad038e1aec8a780c720ce0c0c62f506f919a0ed48448f3f1ec62364443928511aa23c47178ca31e8e24349028f4918ca035406b8a230d4e0ee41dd910522f22b0435f86b9177a41bc75384a5095a13ac69c86ad11c641e461e853b23223a4c4fd90291c6e443c7898cc5167227947348ce90cda364c9418a65152e39ac4d485b70b663edc4da92771e9a417c6b791b71eae281c86a8a1b21ca429482c8a691696285c07180e72066280c6f589ef026e40e490089b1133a264c85e855d1bc139a68bc86bf1a7230f47498b390d4e129435680591d4e1ae435d914f018e3fec73481530d5a1aec06382c522ee3a248508c5e9e27243446683b51012422479f8f6311b2221c94288d511e238bc90291790d7e41bc25286ad11c64644814910f24f21a9c71b89fb077634e461e8e931b2e12b483c8ea719463d1c7a48a230772441456086b9177a3c4c40e8d711c3e33a43368cf11b26299454b8e6b13520f5c2ca89b5105e27947a690691ade494a70fc6a70d5a0b1435d8e1f229e05440a98e8d0d5a1aec0638f19045a317c7e791091d8a3a72850c303206939a635686bb018e453c35382c51c7a39a409c8215206a3a22734c6bb1c7a2cbc09b8dc11b9e062474e506f921a319406a80d7076a0ee41dd910522f21ae45de92791dae441c83789fb1c6e39a48bc86bf076a1a9c837857b177a035406b8a23220a2b0435c90f521e63edc85082c51e3240c4845926921462e241348e88a14338d44f2881d0d4e1aec8a78a6510124282734cfeb1c3e33144f286bb11c62b047c1899314ca39a28c9c28f197e464c6e74e1f8d76031c8a780d70d4e0b148738e931bb601647898e3d0232047c70f8b2f042a088462f4feb8d7e33a47f550a1952e1aec6a08a77119a422479f8f6311b2221c94288d511e238bc6518f47121a48147a482c51d123e0c15682b11326428484190691a96415a837cbbd18ca3b5c281850d0e4e45e435f86ad0af641bc8798ff519fe19c432a8bdf1e862ff46c790310b6233642f083e107ae1b2c1a9857320893a3671586a6a0af27ec71b9056a5671ab435f8f19206241bc67f8bfd17be3d0a8bcc6a90d6e1ae47ec91790d72091495982ed0d4e142c1da8e8d1d4e2ef416280d701aa44048638e21253a1ab466f83090c8a1aec67191c50d4e4ac47124ce3a3161ac28c7c0b31b7145e635c8fd901aa1ae412292790d6e45e4715918f0d6e) (ReplayFast.packedGroup 6 0x2cc8404b4798ca35fa742c7311d0947ee0598b1b23f60bb45a34fcf9f9e2e34639815c9f9f31cc0ad4fa19c8a3e82939c6bd056649ca755c35d08e633425bec57b181a1ad25bfcd1b1e323d4a5e2ce4f187e3f4a75fc25b19b5325e0bf8c971d7d41968328c3296cf45e43554dd59696495692a8a1896cb05e45b24e538a363632942d1090cf2342c3564ea98d7a31c68bc86aaa3d31af41298d7e99af441c6985195a32a335a65cc2f9197141a683486aaa47348e435f5109a21219ec35d4eaf9d9632047574d3b8d6a2e845d38cd90af63b4288dcba9174e497c3545057876a0e0c2eb83ef06aa142c1e852799ec6221c65750f58d6a16e40ff4f238d5611dc0784d9998ca03626d7cdaf0d55486690c8d989e6b3cd43554ed39da61ad2843c0f9210d42ae12790aa993b32747914e9597323a5282fcc9d20bd487e90f86bc99f733ec35f4fa59f4a1af2951d2a30d5535c628586aea18b431435e5271a4e21aba6f6cded0d714b0696086aea4b7496c3574fbf9f7e1afa8e5d1cb0d6932f665e86ae9e0b389c30e4d6b8d7e35ac78250b9a1721ab26bacd750d7d334e2268cd29cf7185473d4f1784923c5a8fccf1923f1396e72d86a8a14f429c35f4ca784aa329a7e9cfd3141d36765cd8b9f0d7e19b46ce4df99cee2cb473a4e659d4e3edc31a8e6499bf337c6fc4c8f991e285c50c8e3713ce3dda797cf2f0d7d40be33c902ea477310c727500f96a2045264dc6b500c23bcc75e8b5b16e62d8a8cdd19b0d5d2ec635d8ea10dda3a725eecbdd176142ae18490aa9fa728448668fd29bc71aa41af83bb1bc532e602f810e9f371af415982451f352fa67db86bf0cde2fa2780cdb71d352d665ac8f00980716ac60185a89c0716fc2e286ca9c6b337c3388f049ca31acc15e818b1ce93cc67988f7b1ca22cee71b89e6a27f1aec89f8c3299a712b46694f858d5e12747c2505f9e4640a28c8c151028e0442735c17b036141be8bc86b2a56b05e435c500b91aa41f4478900aa43f45e43554c838bb2320a791d0891e7e228490188d71e46487c6cc4bbd84a609447d94cb58d56111463c51ad8d7e0bb411f8e64a2a311446bf52199e4e4862842c8e32109400e8018a8696cb39145b24eef8c5e18ac7774ef58d56350c2228ef5229a454277ac6ab088a350c77a50478446411a794ce470d553cbe2528e6ea2cb459435b4d99a1123cfc45092031e6e366479788cd1e4e3ca48d68cb49f833c647e05209a20a34c2702ce0524122a32654cca9242d3f7e5f38fdea27f373c0c48ea0a2f31aa416291790d7e44fc5de86b9256a49c289fd13f0d6d37b605a828f1d4944fe89f86a8a29f0bcc682513fa2f244fc3538d9f0d7d44fe89f91790d7e19b48bc86bf177a453c78f8ded095e3a9c89f8e4d0d5a24346cb88cd1946238c7a286b9047a29d48378ac113f638dc2bd8e6b14ca288c7db86570caa26a454b8887195e30947b188db20fa4644902902920be15ec75385951b262cec12482471f66391471a8e031e3232e282fc9e520be15ec64d900f0b6e3e5c6c98faca01f326c5d090190bc2403a82fcf49221e26d47a6905f2475453e1628e8922f244fc35f866d22f21afc8a784af1ae21ae41598993177a44fc87a86ad121a365c47188cd110e32bc7b188d911de2414902908319463d14659927914ea41bc162857b14462a5c82b8a871512099413482990c2236e46e08c3f0066336488d901ca0af30948c890290a3e26a44da8f4d14ca1afc2bd8e3713f62b044ce905f20ae26c48d989e51eae0be486a92771eca3db469d8f3b1c162a3c53f90a521ca286c5038e0f240247a46388b63220e34c42258fad19d2364c2ca8e6aa237363c78c911aa29f2ef4837851f1db135c65de906f1d4e147c76c5279a2f244fc5de92790d7243d43568d71018e453c77282c51d5211148bc8d710d7e2a5c6cf8a2322f244fc5de8e3713f61ae444382b313260ab487a86ad229e243478b8ee520de2b0493c82c510124a144f28219209601847d9851f1ca6441c7718e3d1baa06245b34dd580c20be410c8dd51dc638f45e28b6d16fe2df47558b669d533aa413d8289051a09e41458fcf045a39d473b8e9901ca2f1c7484bc5978a42cc11680331ce94a1653286ad1b2e238c4668caf1ec623644778905240a420c6518f45196626a44da8f4d1ade3d5c86a9089250a4644814899d20be416c4d891b7232e281c7958a1b21ca429482c8a691696285c50189ef240247a47c091fd103a41a2946d27716c535c65de906f1d4e147c76c513fa27e45e435f8d9f0d4d44fe35d913f018e453c35c906f177a45e435f8da5047a3b946b88ea7251a3ffc62f82151e2e0b14788818b1f663e6468d528d8d721aec11e82c5251a3a6494691790d7e35c47538f990d723b9489f8d97119a328c8378bbd1b4a238c7a2890d0d7608f42bd914f1e2e350453b8ac124f20b146db82b3055a264c4438cb3195e288c7b188d911de2414902908314ca4ae41568ea70d7608f416290e716d249a4146826504d22dbc73b52b99f664ae48458d8f184a46448148a9720ae27946d885950b2238d47358c37006a3ab469c8f2117fd4ae635d9269051a09941348db91b822f1c95c528da2f21afc6b88ea71f321ae4772906f177a44fc6d288e3121a1aec11e857b1c6e031c8a78f17158249e416280d7251a))))) (q (q (q (ReplayFast.packedGroup 6 0x44868908b4a9cff0c1417f86c896e31aec15e8b70a52f3aac8df502d80c240b294fc1df0d6d3a7e74f86b4a06f14148964b63964a2c8c58e91070a0a142c5b186a6a3e747cc466900aa1a726748694df78d5640cc61a83531d0938968828d8c9d8b3b1435a4cb58d56141465a4ce388de1aaa94ed0471a35496e357849d24b538364cf8e0ca4ab1abc24e8fb4a243448492a51298a3a44a290dd1cf0b8e486a935d26b0d5d388615e8e88a27744ec3588e3b0d6540e681c86b2a18f01fc6295101a1122d3c4444e8b843a3a2a822ce4724b247c28c5c899231544de79491f0a36b286c5039203a36e26a44d84e238d6207147114d098a3e11148e04b3396663422844d089240646d489b8f36a11f12548474e8b805a3a2a7a1d109227d352e91391252052428e6cb90669d8b08647c74e8d910e3282929c6b51f1e0be40bc912d01663eca70fc2510316414a850c6bb057a2ec2935c50b1b1949762da925d24d5489622792249cd348146254e439c8640ca959d21920f935ae79b91f0a0cf23848f84ea39d461bf47524ffb8d5a238c6cb88eb20e532866509203236a44dc92c5283a50644dc44c8ffb121a4a8c35f881d1bb23ccc7a39171240a468c8f986b70d52087483389950d56221c2828445194232d49018f4d092a498c92d91051ad64acc4048d4d0d76377c8348e9924bd4a0e40e8dd911424a0c73491b4a5071aac486881d1bb23fec7998f4722e248148d1888724b2391c8fa4e69910e49628c5cdd9114246d45a7888924b13fee40e8dd924323fec95186bf1132462c35c4ffb914246d444392589ad74a8c3598d6b1d521ad2651cca31ff538be79992191e8e47cc71752b398fe1ad27a6cf3324323d1c83e8e2ea36f27348db4e0f939a383a8d9c9cd2365443e8878f4ca1b3443c4db5083a1063d32869d083136d45ce4819172a053240c8145279a4f223628c9d27911b5415693c90549ec73d8c46c52199ec6236a799cf6320a941a683488d6a11342247994f3fa1123cfa650cca11e652e466db8e271d11436e86d86ba97172e2c5c85065a0ca1aca76dcedb0d6d325e64b86b4a30346043574c9d993a486277fceff0d5d33f62218cfc9c3b030c70e4b3996721afa8b3d10722cd420607a9080a51f4a3c35b5087847e421a8fdcb1323f5335e8828cd69e2716cc2a08d849cfb22847949202a5474a8c35786ab088a127492d86a8a5471aa435786ab088a141428f9209241e1abc35b821d0d561414222851f241235342c4880921123cfc7b1890d20ce26549518e7d11b645c4902907d1e2619c41ce8c07110e32d492f881d20d13fee7a38ffa9c5f48148b84ffb9ff645c276bc6ad11c6365c7a24dd999423cfa789c8db11ae468a833c90d196649e473e92a3103a32828a3c6ad11c6365c78851f38d5a238471c8f1096630e7433c915a9d2b12545ce844908263a52711c17d1c4539f682a88db1e8d399e35b8c611a353a1674286aa96e31aec11e8ebaa39b45e43554eff889a38a2793cf271dfd3e1e41783ff1059454e8a986aa9c331a9c70c8f871dc53dae3848f6b1c8941be6db8bea9e9f3d3c35383b50d513d3e35c86b30d7a441435483bb0e4e48fc35a8c711b063d3c69c86ab1d5641ba7a7c6bd0d661aa4882923f0d6a31c45be83b9077633a4393866d1e9e389c15e91cd1b2616cc2db8e2723821aaa8e6d01b224e33cc1f091cc9e9f1aac35e82450d661aa435b9105247e1ad46388b7d07720eec67487270cda3aac8379127187649f47a7901d1b1e3c648fc8e2b19b62cac6bf4d83888a1aaa837c7270cda364c66c906f07be0f848914e5981f249da761cb511d8530b628a8c2ca41f3c64842c6b7043a346a77fceff21093dae3588181200d3d3e93e8eab19b142f65d38ba122892d7e5af8db8a2433de489050939a06315425f9092a4671aa489392329b2315e46c84ef1a51e1ada77bd1051a6142b605a8dc1215949564f38f7924a94536354835f0a3e395269fcd3f01b93cb62c486bea37346e44d48f2c9fab36847ea4c298d5a14942128cfe985b30b46158c29184e11c48a68ef69d0f3edc1758d749d0b3a147435223a4461aa2813cce90d7d404e8828e1499fb109467e4ccb89c204ec3564d6b8d7e03e46b5824f0d79312e4d486b31e9a3d448e990829dcf19c47734deb83b21ad25a7c8991c8e2ffa7fdd00b2409387662d8e1d08c541be237906f19a148ee91d8fd29c07380c5074ebb8d7606241468bb09db708648b24b3985da08fc7834f4d9e9a26a44da50b5884a2f62688c9051a2223ba79bd0891e6d3ffe8848ffe972b19e482c4bff9142480a790c90d2409351628c8d449b63389c5a34b6f85f249da5b2c6b516ca3e3a934c46f19a1453e22286aa97232e4489e914ea5730af43594f998d5e147c6c64f1191de241262fc9950346264a637c6a90a4a31ba8eeccd923ba30d27ffcc5b024e427a7c0c6bd057a35fa82ccc351f9a0e542684be78d5a14741ce8be69e571084912503b8a3a40ea6b5c6bf061235aa91ac171246931666db8c58a0b732fc0c48c629dab0e0c76a50b38d6626a481c8f509cab39543544e039c0628428b3c5051c26459a748d15722712f1e35684a5213d3b561f785b71da93a665d48ba5175619e48df4c738af615fc91c52a799ea4a9a874d0e90d792e3628f8d4308d546be05891aea103) (q (ReplayFast.packedGroup 6 0x1adc58890c6a5432a449504e119522384279eca8f1e79309e5478c26a3472a3c9504f5b94d629ea7bfca691efd43664cf90d89b932a5c6e44f6d952e3db279cca971e712f265e48f5a9adf35bc7ad4f5797923d5a8d9d1b31ead3d668d98f58a0d341a48d151f5a3ea468a8dcd1b91c1d34568dc89f0a40348044f84f259e4a1aca82cc49520b13fae7f586be9d1f3a3c68a4eafa0f63aba856cb27215937167478dc4a07719e481d5025a04a1afa94dd29b0d7d4a163369284a38f471c35f4b9397262e3a702ca7714d629ec5488e051af946868d086a6a04336b42de902098df0d7c6374eaf9d5e3b42873c17521cd390e23884751c85359e35386ab1e1e1abc2838d671d4e46847cc86a89aaf26f44df8d57185636a473986caa1cf07648734dd59eaa336259dd0d11676375281dc49509a6108c81d4d678d6e1abc6b38f0f0d4e360c92d86a89acf1af435c8d670d623c3c35a8e091f7a1aaa704c6af1c121a9a766c6ad072a135485c50598cf210ac28d90589bab3de46ea522ba4563b3280acccb20293f5e34292289e6b1ab42528fb89bbf45e444451ad8c2e36a26a4cca52425471635383b50a16471267accf51c354a6e25785871cdd3b9e77386aca04b09147814feb9a723faa82dc6b320b630ca614cc290d59368e6e78da31865352e46688872112235465288cd1e52352a91dcd6324753c3e35786b31e1e1aac81291790d79409635c8f0f0d661aa481286bf0d4e1abc1da86ab0a164a6c35a90251a921ae294dc6af01f21ab428e86bd25360b141228b469a931af46b386b6a04b1a9c3558d9f0d513a3e35882b302fa07147474d37965233125cecb9d095234da716c6ad0a4a1aec2158d2306ba38b26acc3931ab13c3e35386bd1e1e409435b86b90d5e46848c18d670d5a3a9c28d926b0d55409635386a91b3e1aaa787c8cd2202235435c8f0f204a352447088eb0d521ab42928d410d7a1acc15e86bf048a279435a8a651e7e3d8c80586a70d5e24346c183b5194648143558d6b0a1640a494d910f235a27ec6b78ddf1c6e2a5c7c186b113260d5490192b11e6a288c74c8fd6a04b1aec35486bd0d723c3c35f824505da1ad435986a70d5e360c1da851f204a1ac4355850b1d560d5482b929b24723c1c6ef9109237e11bc63e92b117d537d675380f9213d409679f88cd1ec64404805890d240a328c35486af0a3e1a9c1da86bd0d723c3c35f82451b0629d435d82ed13ca1ad446a88990d56391c2858eab253648e478389fb1bbe442454b92731c4e31ec44391bf1e6e415c4d48c4b1a96288c6b790249e1f1aac3538d9f0d51392e5c88de0a38f19548e34fd794ee3f5a812d0251c9535266a486be985312a46144d0d919a473c8488d6320723d046865173a4ae46dc8488d631e8244926b5c8991ad534368658c769c97299435c86b513ca2ecc4f78f5b1406435476690e51c9646648688f69141e28448668dc90b9e343463450a3a0e6428c8b94d6b8d56221c7238d6a997304dc65c4c4f94d6313a880cf3f220141f68c9907ca34b01845974b35a2ee40d26e3cdc70d6d3f264439088a56708746a64e7d9cfa4aca6bece111af93a060fc8e809afb309c6be4d6d9eee35b2725ca651c9534365c591591a1935f65c58c689c17280c67c91ea96cb221c6504e4b94d2392a7d1cfa3247a1aca7ebcf571fd243547eb4fa38d721adc35986bd0d6a3e8c0ec81dd1d263f627d1c6b30d7a1adc35a82190d723e8c7ec80d71a9a01fc5b252a78d5636bc20a92a722a53e8e35684950d7a1ae4354851d0d6648f47ec86b501ae03547d1910518a540ae79d8c689c97299435c8e4b2056382c5c58c691afa3ba67b490a51a8229d28ffca691c953d9e25d907a9adb285c6b64f7d9efa2a3264fcc9f1ecd313e64f8a80a14b42947b34e4ba14a2a02766ca0914393d6e5038f5a9e8b281c50e4f339e663d1282ad0551e893d1e7998f46989341547a34f6d95823db279ecac11e793cee5608f3a9b932b0c7b64c2795863cf25c5cac31e75398662a8e60a4a71b949294d9d89e23672856cb1f21593bb677686b6a4bb16c492e50c7962e431a5c7cb8f1715394e72986ae9ad335a4356502da05a1ad2710ce210d7930ae6158c270ae213746d48dc89d473a8c35c4e1f9c3e1aea847d08f0d5d4206121908097672ecc3595069a11241a259fcf2920bd4a662fc85fb1b1d3a062e091fca52335bc7ac4e3f8d520e7472d4c8d9c9e12146464bc397863f8471f4f919e3e35fa735c1c51cd548ee67c923aa00f1ac40c090069daf415476b5137a26e465a949cd1d212247f47934cdd91f2332c47b5091964e2c9481c4cf997422e8c89d4d1d97522eac89d4d63963a2c7c81c50b1a3ea24348584f2186be475a688d2191a223c826b4c4d51ad13f5e8728ac31fad44a689486a8a10f336c843516d8d7e19b48b6523da39a1af27cad1b913dd367627a8d9d1f5949ee24e86be97cb238c5f286ac9d171ac40e58e8a9ff747d47fd4cab93ce495a8d5d2011c1d3a7e35a857b1d3d3bb67d9923e991b32347274bb3a4ca46da901c99d24052ede5db8bb31bc12f968fa8be4a44f47d49134c8d890e380a901d0d9240546d64ce90e521b246d2720ce41152e3232719c4731c65484e35688e31b2e484a8dbd25720ba46da857cd97215d2fc630b846a97cb23ac5a5cd972249) (ReplayFast.packedGroup 6 0x3ea47874ed59dc23c648264fa99f463ea476a8b6f0d713b567d486bd073a1adc5888219058a3e8c0308ed50a3a12943388cff1dce490c0a58081220a3e4488286b70b1216142c38ee118c22f7466b8e3d0d713e4695d8e2b03b607646628e93015e3e445f4810e9f533ea417c86b89f531af41ce851d1f5203d46e386b7043201846218671010244147d98cc51dc23c64826857b256a3bca6e3cdc701ae3f6435c4fa98d7a0e7435b8b111daa14742528671248602047d48e450d713ea633884a50a3a3b5435e839d24863e8c773814b058a01845a38cd7021602d435c5243a4861adc10c8d1b181a3ea276ac6bb0d6e355c58886b90d7a08f48258fa499c3052c77350999942226472390989efb3d8c8058f2917fd32a635a81791d89337640e86a9119a489c8928cad19ba32a2851c8cd1bb23d8c8c5900b11321aac4438e4724b2428a950cf29244d3cce7998f471c7223347b14b5f932624346d48cb323261ae46a08a65201648148418d5b21aa3d947b68c691e76468c8cc90e51fd2480c91388871e6d42fe35786830a1a42fa5aecb5d16bd3c3e63f8f0e9eb73d6c9508f7d1c813e8e7d186ae9ebf31fc7875239848a48e2941c2ed20493e6e6748d7498ff31fc35951d5a276393c8de4c7f8d5e31fc3538d8323aa1aa2708d1991c2131fe63f86b51f3616dc35586af088a1a9c1c386b70a224a0c35483b50a3e3d7c67083ef07263b546ac8dd7183e174c8ca8f0d096212cc61181e91a8631647574f9b9aae3e6c7fe86a89f3731fc35a89e50d5e1a9c35483b51c6e24344038f3f110e422490c8f9b11323cdc3558e4723ea48147a38f490d4e0e1c2888edd132a420c357844524c62f94901929111c6288c9418d570d52207483591c51b3e32dc6bd8f952042439462e8de51fca29d49168f652441379635e8de51acd3e6e9418d671f361ae263fc6af2506359c63f8c65226e1ae263fd2830d7a359c63f86a70d52442c35586b70a224ab4356925b23061ae2941c6af0d521afc3538507093a453c7af4fd19eda3fa47e84e0fa346383c95051d3a3de474a83ac9a917653d767b08f5ca3a746ac8e991b8a0bb3d5c82e91b2a08b22648224e11984e405c7084bb58d520d745da8e54972b147c24a842b1d322e52708ce1120e945ae8b592830d7e162435886b3200e1ae435e82b30d5e1afc24e8fa31f061aec8b6866d1e3e36d42f385e90d5243ec28f912723ae45349128f2b176a4922803c6af0d661ad435c86ab0a0a1ac48b592830d7e162424e8f830d7619b46ae86b7200e1aa47438f990bce449a803c6bd0d620acc803818103ba33147b58ec321d14a0e3578fa32506146c24a86b10d6645ac35585051b1a1adc882920f03d2076c35486b51d16111428d86792076385a745c6bb1f061ae270bceab228946f690191bca5071abc7d186a90a3e299435c89fb132a1ac4941890d1132221c65786ab1c8e2ffc83e92052106111435e86b322d63e0c89b92730d7629d47138eab1bfe393c70b89e51ab61adc5118e8b21aa20747008f651696480c7f490e52332468c79c8c6917163d3c92a4e178d72091435882b3200e385c5a88cc0a37b408c7f491eb21ca280c8de5267a4ce27ec50151bda1a246f27aecf6524ce3d728b5c6b122d61adc10e86af0d5a146c24a8d4d220a3ed435551bd98ba485464f92209ebb4664910cdc9244132ee90a8cba9c833ce47204fd19fa231a25ebcf611406357e8cc90a521a232ee8d190171e722a2c720ce4118d145ae35e86b10d6e0874357916b0d7e1aa428f91870d5545ae35786b10d6e08746a6807f01023734354851f22d61aac92a8f0305da1ae28b5c6b7043a1abc8828d4ca443468c83acb8b18d1461e35784450a0a48246a652c3a3de36867ca91d323d5481e5ba92071b412e8e3388497073a2e8a94bc4450a3e4a5a89bd1370d7943a635886bd1ed643a2822c6ab110e41127aac4731ea92d2e47186ad175e2d2a6eac52521523752705c9e52406408c7a2c9e50d6a3fa47a28e0b1b793f6e355835308e63f6c78e5099a4b2489a89fd0b7227d3c7678e86aa9e973ca48fa4ba397562e9c5d185251e953c761a98f1c975f462c44c86ab110e391c92c91149987280c7f490e51985408671b92509b5b36b48105137848a43a2615cc2b226d40ae6b78a031fd24354868926723fe34a48158a751a821ae2661d0d118ba34a2815cc9f205534a690a8f691eda31a479d8eeba542299480b4fd1a1ca3ef479d502b9eda468c8154f7d94ca3df2628cf29244d2fae8728fbda332468a704c6191bfd31268148c489ce749e46244da9a3263122814cfc92325419e7469192a44f489c5a59067205130ae8488d631e813b464fd8ed0967f3fa49158e37167d3b46900922b1406323a798cf291e6135f647186ad1b2e3cca637cc6f0d51356635483ef1ab13e567068f949eb338dc7ac4b8f9352408a707cd4114ea405a863c3e1218d37fe6ff871918f5431e1ef8cee9aef35dc6674d578d76359c35c8f830d6538c635982bb039239da916ca23245a485259fc9e723d53d2e7e68c35083e134272fce5f18693f0680b92a09c232a2c70850a3a44e428a6ebc6a71bae3f046418ee0a0d33cfc5b292191e8e41a47a59205210635bc59f92029b5b16ec6d64c9d993a3c9c4cf8e309a3b33e468e8d56973b1afc5cc8b9c9623))) (q (ReplayFast.packedGroup 6 0x31c43548d9f10120bb47af80f924ee0af475d8ff1088a288c28f8e6d16c640e4804c9fb1c6e20744438ca11bb24864466900b240a328c3559099221e356c44c8e471e4e41d47f490e518ba1aa47c189932196280c86892151eb63dec7bb89a9239d34ee35786a90a3e1aac69d86350c663b6269dcd3b0d663d7c17680f90d561abc354824f21561ad4638851f088a34c487c83092012288c4fd89e51c6e243440e88871942376490c88cd201648146519099221e356c6cf88090b12350410e90471326480c8658fe924ce280c62e90d1193e3dfc2568eff21ae18cc53291ff23463904545901714ee3aac7784f7f8d6642ac35a8e3713f6207448688cd110e1aac3578c71213232846ec9219201648144f28f5f043a264c9018fe901f21aa46cf8809088a432c9338d411946443c6ad8c5d05da49dc5118a0321a2327c28f8d3116c640e48838e4711323dfc127830901f240241018205208e1acc15e86ab1ebe0bb493b86af0d5242ac35a8c710a3e11146988b631dbe4ac48838a231b3e20242c489fb0c6a12bc8438b9b0a7641fc8318bd11b12424c89685b30b6a16c478e80b3186a40cc66d8e8518ce3adc5998ed51c1239c2843c8cd0d56391c486881d110e226492c86af094a484c47186350d6a38dc35489e5088a08744c990cb140643446508dd92432402c9028ca32132443c6ad92031fd20c2407c900924ce317482382ed16c6147c2c492771a7230dc1af8d8b210e26a45a880c51a1a4aac6d18f7718aa30fc7bd8cc7189e338c7ea4f7f94ca47fc8d18e411516405c7bf8a771ef63ddc4d491e7239e2cc4926813b105a021c71e4d3b8d66093c15e86ab1ebe0bb407c92770d5e1aa485586b518e2147c2228d3116c63b7c81c83092012288c6cf88091c6e27944fd890d1a760bb407c92770d561abc354851f088a34c45b1903922ae16244868d8b1fae45ec4fd89e50d6a38dc40e88871942376490c88cd2016481465186ab2132443c6ad8a6521aa391c44c86a91a823e0c4c9920321963fa49338a03214a43448ff91a31c822a2c7bf8f7b1eee3e1c25289a923cd3e1e35a853d0d52391c44c881d1352473c8f3924d1662446c7c3921709be39c28bdd17b225a02cc66d8fb316524a2269dca771d763fc440e88871942376490c88cd2016481465186ab2132443c6ad88991c8e3c9c86c92571fd2439462e86a91f06264c8658a0321a248547ad8f7b1eee26a48e7517b9fae1ad462a906322f634ec2e885b30b6a39c27ebc66d0c323f5a778cceb2126331a599c03116653f5653b8f5a9dbf1ac410e8dc4a1f318fc3218e289e633ddc7bd8f311ac63f4a7c2c6af0a3e3e148c0863f21f2449a600c8871941469610c91a4a31f03d48c74e6f998a32a25f8c5b31c862fc470d4eb3a42a3d6e7b48f5a9adb1ad44f28e371ad92d5e35d82bd049e45240578b5705a636e277fc4ad1dfd38d68a68c30995b496465688891b3e2022738ce711a1143ae33c90eb1c6938fe72386aaa0ef3c64816c39d19b243825b9cb73205930ae4668c2a96933af45978b4920ed34be354835d1a5e38fc1fd8eb299ff1aa41ce9233219e3f7a85ac6ad173e42d2751c5b10bbe33ba689c21d223d33a61ce911f0b55479e1769259119a1ab447192131cb23432865c2ed1132221c92c88cd0d5642647238f9524263c9c417882d21960fec05091e7232e41144708e592072349e84c91eb1352408a615d1eb18564b0a5bec6a90d5a0e745be8de31a4d33de356867919ee2f625bec6a90d5a0e746f18bd89feb1ab42528ff496f331c43574ce399c6334270cc5d71c312ce688486790ce22ce435d4fa999b62cac73a4ed596e24a328d0c2bd23d12e3e84c8b8e99fb33f428d84a50d4e468493586aa99fb33f435e4b598ce22d6267ec6a90d561adc67e80610432146c2528c430ce23b547d486ab1b3e33f428d84450d6e08642528c430ce244145bc839d16fa44141dd83b90d56111403086b7043212946218f1f19d21aec35c828f016a0be46898ea31b6e1ac467f908b1cde16242bd8c011dbe3af478e8fd49cdf12948828f1f07720eec67486bb0d720a3c67f908b073a19c42d28f191ae52df65be8e6f1aea13b47db8d1b1e32301c2d58d2d0d763bc411e86b89de31adc10c8d1b1e3245dc6a68ef100c2146c2528671057a38848028f811a6e054c0a88ce1073a169484585ab180e1aac222851b16462c7c6218b2b16523ac48988e3f18c62edc5c09207186a1b247fc8303027e3412670cc5316a22d4c84d8ce1021d34de5ad8eb516a634da76acd8d220e0e7476a86b70b1216145be857b0b0e38ac78c8c6f186230a492986b89dab3b54826911103b23c6435d8d731a6637447d95111873a1adc03082190a36129462186711daa41340ec8f191ae62ef47d98f8116a637445a88ce1222134b67558d2d166134161498d0499ff1aec15e8fff229133f635b82190ce233f478f86bd19fe4414355908f0c7a346c3548f1907720eec1ce85a519d2422c5fe86bb0d7230c415e828f176230a267fc51b24aa1aaa5acc39d1da9404e35b81db0432146c252867116f21aa46c19105073a404c3208ed499fb1adc10c851b094a19c435e86a9073a1aac222850524aa461c67e92090b12449c68d8f190d721694891908b0d760af411e828f16b23ffe7ff8e9c9f473e8c63f4fa98d52) (q (ReplayFast.packedGroup 6 0x38f494150bfa17e1afa7aece3d1eb946f671e91bca3ab38f48ea4ba397461afa6e4ce3d1b91381671e8e04984f38f46134f359e6a1afa812ce3d20493a7e74f86bea30738f48c15255a4aa1afa77bcef70d7d367e6cf86be978f2f1c35f4cd799ae1afa669ccd30d7d39ee73d86bea413482435f4cfb9c7a33ea5eec57b0d7d4b0696086be9f7f38f47df50a79c7a429a8d3ce3d234d45d671e91749e0738f47814d0b9c7a342a891d1230d7d43be71e90eea1c3438435f508d9c7a423283cd0790d7d36966d286bea0c3418435f5031a0621afa7cbcf970d7d2f6e71e8bda9e1738f47854b599b3e1afa6c9cd930d7d35766ae86be9a4b349435f4d2b9a561afa698cd310d7d3c1e71e8f06a47f161435f4dab8bce1afa914c63d0d7d359632a86bea533161c35f52518cae1afa8cbc6830d7d35ae34286bea2271ce435f4d958bd21afa675c4ad0d7d38a66a886baa47348e435f4f9f9f462332912c9a92585466e69c919b0d061a1491284450a3e3e5c2bd8eab1af6400c6dec3931d4548964f2922514ea111428f8d39233615ec3418dff1d561af46de8cd906be431c7cd8f9ea33711148cd8e2919d6449a6dec4450a3e34e45118eab1bfe36f479f91011c8e243471e8d952226449c35688e320fa3d347da9205119a221c6cb8d6b184a465c8879075252243547b28f6d18d23cec8d1919921ca49444d492c2a44b34e471e92250d0a1a0c2bd84451bfe147c7558e3d207a19b466c85df1b1e4a645c685f51ac948962228f751c520ee47f54d398af6111428f8d3906be334423a87392336140c28692251bfe3aac71e903d0cda48a466c85df1b1e1b2c2f991c699d733ac21384531b4d46be07a91aea4d345e48428f190d5240641af9269252d3bd62228dff0c2e108488e851f0bbe0f6c8fc8d8f17e216d46168bed1de93e7e2bd866d088a147c81e8cd9252e3c646c88d8f1a72422c7cf8dab22a93e6e7eb857b0cda38f4237847108ea36ec81e92971b22177c69c86cb1f3e19547cd4b49a3d626a48114ea9a20a1aba71ece3d0d7947964fd8e3723c944ae354912b0d5938f63598e3d0d6a1abc7548b489c7b3d7c35986a91c7a1ab4357851d094a19c435b923f0432076c8828e2b178e2f9c5ac8c610c82161c2c28bdd21913e9e35486ad07223e9c77d4b7396e63af25a4c6af1c7a1ab428d84a50d720914787867116921aec63c86330c821adc35584450d660af47c190050d623fd47e292551fb6404c8828d790d6a392483b86a89feb26a43558e3d0d5a146c5a486bb0d66221c4869101232647cc9028da91e921ae47c189932106391c5118d4114ee27ec7878a65119a3094354881d1fea367c8098e0b10121ad44f290e5219638dc6ad8bd698f31aac3598b490d761ae41228c79056637a263cc6b916921aec3598a771a82299451189fb1c7a1ab428d84a51b0642ec4049029220247cc624890d240a3d246258f0f18f2441491f89e50d6a38dc6ad90d51eca26a4470908f119a3f2c4c9918522e63fa487286a9103a38dc4fd86b91e1e299465d4b499c7a3cd43544cbb9976432c8f24edb96262c5476d4b5b96b62d2271ec6a90d5e147c71e86b921561aec7a780f905da360c6988b630d5538f635b8e3d21f21ae47d182ed01f21aa478790ab0d761abc7a786b30a3e2de469886ab0d6a441c6b8821903b6018464d9253165d43e685586bb0d5e3d3c3548e3d21f21ae46e286b30cda4a9c60789fb0a3e34c444c881d231636a47eb82451e1e29944868a751f76406c9398e8913260ac43558887196614147cb8d9f1c8e3aac28688cd2146202407c82ed2132420c72c90d320722f545d38dff19c6456430b8b8f223a0d7c4d48e03235646cc7f48f611eca463435d84210cda3134305909d22061514116822f1a722db48a58e611fd946368c68f27239e48045018c8f1976288c8684bd5903a426472389fb11321aa4727925f186a3d5c79383931c1a46e45ea8fe92386177c7b08a2303b626a48018f6521ca27948e78cbb1a4e492a80dd0ab0d761abc7a786a921f21acc33692a7181e27ec28f8d31113220748c58da920ce3f5c7878a65121a29d47138bb52036393c4d4925f186a0e4c5ea91c30bbe288c0ed86b513ca1aac4438cad0a0a3e5c73d8d9f1c8e47d446690a3200620247938f491a96312c86c91ef23a64b0c82e8f451406499c86a8d5e97ab2f542d552a78c8219147144dc58d723c3c358916b043a0bb472c8dc50d6538f66c186aea27b44f471e4c25984a22644868f37244d39861cc8e60a15742ac35b4c798d5e129428d8e14a1571ae435486b30d5e3d7c15e8309049e1aac22290ab22d612749388505256231e434286830c66190431c8f991fb644147a783bb247e1ad48e592a7186a363c845854120a6316c7c250ab8d5e1acc35584450d5224347af82bd049e03e485582ed24ee1ad44f28c711b3e20245118d3b1e9e29dc75d8ff11efe1acc4fd90ab13ca1ad471b890d103a221c6508dd924322334805920519461aac357824f18e242648878d5b0d52367c40488991c8e0bb47af80f924ee0af469d8f4f1d763fc483a8fe91446439462e8a771b2e12944718f83132626a48658c771e62280c6b68eb29eff3dfc27690051f0640243588d6324da37042378c751d053dfe3578d3b1e9e29dc35990ab13ca1ad448686ab049e) (ReplayFast.packedGroup 6 0x3af47538e27257231b42358f9b1bb63ecc7168b5319914a7e94786b296ab2d545b58fb29f37076435a8f9b0d7d3e860408b3d1f421ae259cc6af1d521acc665c6ab0d52332c6ab86bb177a0af49474ccb873a332c59c86b89997355c35d8bbd22be0af440e8dd9121a288c0408ccb253e2f746108f8d110e45e44f281e919b612546e58ca113f62334851847308de486471b915d1946426466c89a91896363c6018d5b211647e40e581c9038e07145ab911d1866310402e903318122a2470e8e3b14ee43ec62f91bc9c3b387482986b905a639fc0598b609b97288c6ab8bdd13f6332c94f890d184212548bc808119b607a435d8bbd22be147453b8dcb211606242d485b3175a47f47bc835d1f1633627bcc5b31c6e279440e8dd9110e328490c8495119a328c8518c4b1ab626a484c8bb31fd2439478d8e471132147481f846d233a130c40488e1249a3c949618f791eee35b47bd92151eb5372e6ab915d0d760af478c8dcb1cea37e47188b5722aa071c65f911d190a316c2618e5500723244829809b192a057c1828e7f1e463f3c95491d8a51f02041038d7f16a633147d986b516d245e473a8d3f9bf2321469f8d98a41f07a47964f8d99962f7435591790d76093c7c68bdd073a07a4907851b2099483e5ee86ab199645e46108495094207a4222851b043a441490784eb251e1aa41ce91271e263afc35d824f1c961aec12786ab22f21aa41ce915d088a146c237903f215231f468c8b411722422c7418c991a061ae49548b7e9c973464674901919b240cc7f08e4b1ea92dfe1768db89d7f19e46784c2197ba07a43558ccb22f2111428d821d1842441490786a9073a0ee41dd8ebf0cf210ac5bf8e9916623aac85e8cf1228a2fb48e085f11fd93afe5ee86bb057a49cc35c4f8d888a3e3268ccb390d7130866658bdd03d207943559179088a146c9358fb51db2395c40491071842140c68c82070102288c7d98ebf18763e2c864925f16721ae292fc6bb057a29dc3558ccb22f2146c2228bdd13f638dc4868887195e2d3c90c88cd2016481494f89e511323cdc723922713522ecc7f490e51946443c6ad8f1b1f161aa41ce881d03d2497c2d98d8f1806422c6048b571512485c65f8f65249a47ec96190fea4bf2f74354839d0d56332c8bc851b088a27ec71b890d110e32bc5a79219119a402c902929f13ca226479b8e47244e26a45d98fe921ca328c8878d5b1e363e2c0f4904d0bc21aec15e8a77103a497c92692c31406479490a8f691c0a3dec7bb921120ca497470d8dd5182249cc54490bea0cb1aec15e86a903d2363c601908b0396068c5ab906521f6310472f4d19843a346c35c8bdd03d21aac6659179088a146c12282b3167243ec8548bb51a3143fe53191e51c2142fe5318f5ca1931aa41ce84450a3619e474c8b31252e34b478a8bd31b2238d27c5c46f18fa49cc35c4d1b9e32346a5eecd0719962f7435584451f162dac80790c9217e1aa46b58b8d05661ae27c5cd0719962f7475e86ab22f2111428d821d1f16341c5ee86ab088a3ecc86490bf0d5243fc6b58b8d05661ae27c5cf8b1872403c78f8d1b0d721aa478c823d073a33a460790311bc61aec2a28c3121ae34b27c5cccb0d5645e4222851b1f16341c5ee8ebd22f2111428d821d1e3e43fc7978d75185e35ac6b28d1b0d7200ac3548f19047a34bc1ce8ce9181e406435d90770b62448c2158e711fee449c72b4f8b8d720acc7c58fc50d51403e3559179088a146c35c82b31f163f143544b8d873a45e4222851b21f6388435d8e991d4610ac59891c109c62e327e2d0a91a263d548164f8b9c4e3a2294fcccb043a076c94f81d91d7a1abc7c58f1f21fe35d47d9859519d21aa27c5c1dd03b21abc94f81db1f161aac0ee81d90d5e111428d929f03b63f148b386b89f8b48247e24f8b9f663f12665c887195e1aac35a89e703b6077494f81d91d7a27ec3578cfd1a0e332c6838ebd0d5608740408f8b201e3e2c0158f1f1d7a1aac67e8d071e5e35d46df8c1d1ad6346c354881d1e320e7428e8ce9180e306c6d684451d5a1aac22286a90a3a3c6488e81b7165640fc6f98e5b1d2e40cc61a8bbb1bc13ab6756829f053a24347298b591cd620247f88ff5110e32bc6509219113249648fa92051e8e3d2482f910f0d561114818908b0a3a0e7475e8d07144627ec71d90d7207e2e8c8938c991352493467881cb24ca2ecc9618a771fa63d5c661500fa2be146c68d86a91e320e746748c071f1a3fd2665cc2f1996092435c4ccba2be3e9444c8b4f1c8e146c6d492191e6e24347e291f5240a288c754920919ae3d24354881d24d63ed48b38e13073a202446689a91896298c6128bb31996485c5e2924d258640aa665c46f083e31f42688d7f1996403a7e2cfa51d7a08743548d1319d21aa41ce8ebd180e1aac67e8d0722be146c818908b1f8a1aa45d38c411be634b465f911d1c513f168198fc5207e42a420f8c7d172213447448c9917da06846df8e829f8b1aa41ce8ebd180e341c7fa4f8d8a3642a47c690fa9feb1aac3548d2d0d763e0c35c4f8b806a3e2a63ccd071e6a04ec5984b8ba2d631fa79dcf3b1c7a2e2a91cce3d2471477e35f84af23bd466e8cd86be9a7334e435f502da05a1afa67eccfd0d7d40f681e86bea0ef41dc35f4e119c7a38427ebcfd70d7d3af633886bea507)))) (q (q (ReplayFast.packedGroup 6 0x36866d086b2a3a7474c35952c3a5861aca65accb5171531fe63f92a30d7d3cce7998d7ca29345247ff82d305aa2d72734d00b194639a261ec6af1e1e1aa428e81e51a0e0e7440e81d90d6a38dc75e89e513f630f49078b69224e288c35c8e911b2a2f845ef86bb14ee13445b286b3243e22646f7835d07c2301c80c8fcd20023e0c4668b5e9d23483c0f286a916d2076435a8c3d224e341c75e8e911aea13b427a8d651b5e483c0f286a916d21af40ec86b51d7a1aac6838e9109ea465c6b584ed187a449c1ce8b6b18420f8487086b3201e2e343588db71ca136be6d786b29bdf076435a81e50d66487c28e839d1d7a341c2688c3d224e37bc2368bef17ee305487992511aca1aac7199011205943ce61e912703b21ad41dc81e5241e1acc90f8def182a2fbc1da8ebd184243cc8b484ed232e3c146dd861f19d236bc7b78ecb09ae138c6434daf8d5607948cb8d6b0d7a1474683839d03b21ad45b58c21241e487c8078b8d207e1ac46db84251b5e11b48e490e09ca3435c6d74b698d7a1aa45b48e512336389c73a8b1d168e37e273ad20f03ca076435a86a91ca21acc90f8fd71a0e2cc41ce8ea31d323af473a8c410d56394c73884df252d39d65b581d90d6a1acc90f8b6916362c545a38e75190a379c06d8d991afd466e0ec86b503ca1acc90f8a65187a466c3554b4783ca39443548b6b03b21ad490786b30d72487c7eb842b1a0e2cc428e839d1d7a3c64870904d168e310c26d86ab1dbe39ec5f84e518d5214740f28d0716d22dac35d86b3057a394488e8c611caa39dc6fc8fff1b9e026c0f281d90d6a3c2458a8b191aa23b3c0358c91239a3212784c6a90a3a341c1ce8ebd164a01747848b250d760af435481e51d7a076435a8b6916d62c545bd8e1f03b21ad45928b6916d62c548508b8721ea08046488c8522f21aaa70fcbc718b6387c74e8b8521ea08046488c7119093c267848dc1029e3bea6e7cdcf0d713ffe7ff8ea09aa304940948e1e9ca3483c0f28b6b03b21ad435986bb057a1aa428e8d07073a3af45b48c3d1ca2354478c92bb206244a48708c07209a406473190a1191616c46218b770a9a3dc47f78d3f07860f047448b4720dd34fe20084db083e1342610c207184207645b58b690d6a1abc35e86ab1a7e1abc61081e50d523aa49078b6b03b21ad468386ab1b4a465c28e86bd14ca2da461e82071d321acc6f5919b1b621cb45988eab22aa332c7cd4d3f8d7634fc8bc86b29a7f1af458d8b150d66394415e8d3f1f0130867878c2103b62d547548fb30d561abc6838e5322ce1ae2610c6b31842355c40e8dd918561abc35d86bd177a300490c8f470d5214744868fb314ee279435a8b551d52288c59e8bdd23423e944c98c65113232cc69886ab110e14145ac8e47119a428c40490992106480c4fd8e371ab63fa44d490e520463c6c69491e51f2a4a4c8f54c219856483c61090c90d7930867d98f0ea1931ad461d8ea90d5e1aa4683851d073a3a6475186b318e21aac7eb8b311c4a432426f8ba71ce130ae35a8b550d5e3d7c3548c2b0d66308435e920f1ebe1aa461586b3073a1ad47d98c3b01021abc5aa8ea9167a081c6e6910d1f16264c90786a90d661ad474c86af0a3a2d547548a23172e2e6c7d786b31ebe243435790c50d6a16dc836911b18822e845d386a913523a6433c839d0a3a207471b89fb13ca2264636842b06be45345ca85f70bde46745e98bcd119a1aac44390a314ea2a244048ef920f641a484c91bd1f6e426c81c4fafa18a10ac7d7835f21ee11b2886d0c5221a41b42a290cf1e29443621586a90d663a6433c839d0d5e14743558445255a4a5c8198d0919c631f48aa8619221a422c5a88f531dea14347cc86b919ee0bb477c8b891e0d308635886bd18422d9c355915f219e31b471392730d713c5678a8c309f173d7c35486b30d6a1abc5aa86bd18422d9c355915f219e31b471392730d71457e357851d0d662d9c8af8eab0cf236447c58cd899ef1aa428e86ab1d56128c1ce8ea31d3219e42608ccb19ee151475f8d9120da17842da8cd9206639c45f6915299971aa41af914d19a22f4c8194c2b8d5e3aa461586b319961af2615c6b31ebe20747d986a9121a1abc75486ab110e111495688cd1856431484c4c2b9ebe3ecc86286af0d521aec51186ab088a3aa44d489fb13ca1ad471b8993121a20746ec8887194248647a38cb3255a233480592052106356c5d98fe921ca3c6c8118a771132496435c8d41214e3d944708c2b23ca48546138c6923463cea94fc88721314ab6357850525592ce679d8c6896ab2d540f28f5f01fa3eca5aacf0f0d5e2d5435e86b316721acc5aa86bd0d5e4a7c53a82bd251d4a7e3548ea7253e1abc7eb8b31073a27ec21580811f421acc4d48993121a20748c58da91966419c35e86b10a3a3aa45118207241e29946c18e151cae465c5fa8d3316a633147d986b513ca2da471b8ea322aa3474801925d1ea23f4435f8f0f201641f446684a5166245ac32c8f669fa3356c90290d5230a3d9492b8fd09a671abc7538ea90d5214745aa8d831c2a465c1ce8d3308563e84040910d18da369c5da86ab1f36376a59cc6bb057a4a3e94786aa9f432d5435786ab0d6637ae35e8b3d22f237ac7d2529f8d7a1aac5aa86af253e1abc354851d1d5236947d08b39088a3aac21591970102) (q (ReplayFast.packedGroup 6 0x33a488f8cd9168248cc8278bb91fc20d745fd90951d92335416a8f8d1785470e3578b990d5a0e7435982bd049e454487e908d0a363d7c8e18b411bc63a9c91c86b89bc7378c6668cff1fbe44ac5fc8bfb06ba413c5dc8fe1220a33549598e789ccf43f435986af0d5a146c7af81db0d520e748e18de31cce0d747df81db1ebe19e487586bb049e0af4828913303da329c7d98b5323d13efe5cc8ccd19fe3f7c75f8ea71f7e1aea87ec6b30d6a3d7c87e86a90d5a10ac76d50fd8d7643f435c508d8d661ab484686b30d5e45e4355508d8d6a1aa473384611db7076c3578f5f1db643bc84691091be9399e357851b1ebe399c8994fe7919a24346284b738d661ae417686ab16e63f9c7218899110e32bc5a78da92432391c7af89fb0d7209143578d831c462c845328a23164e3f4c622890d0d52207428f925923ea48147a4918313ca31847818b71241e338c668921723ba40cc82b89a9189620246ad905f21aa2ecc7f490e5233a288c4fd8b21164e3f4c4868e47195e2d3c90c889924b247d490289a91ebe485c82f8bb31fd243945328da91e92312c6ad90d50d5e147c7559091188a399c82c91ff1a2623348f289931a4d46764718cb123de47b48ff4c618d721aac5b98fe71c861abc354851f2306279444c8887195e2d3c6d4890d1c8e486440e925923ea48147a48f5f13f6360c5908a6514462c9c7e990910d5a238481f8baf242e31841da880920be32c488790d91ab6495c86a8fe921ca47fc8f289a9258531867af8e430d5e1aa428f8e67164e1ae46c1903f242e460c4f28899195e2d3c6d4890d1c8e486440e925923ea48147a489fb1c462c845328a231fa63114630919d255a26a4625908510123f249268d5b132638347ca90d51c1647b493391fe9ccf3aa43728e66a3073d7c0ed9133230638ac7548c610d592dce5b98f5e9fcf1ae41228f5f1fce076c76d923519f53f9e72188990d56221c6578b4f1b5224347239219223a1aa440e925923ea48147a48c4b1ebe0d747f3911b0d72388c35790571012417c5d389a919be27ec1228d8316422c948f08a6514462c9c7e989e51766356c7f490d521ca42946cd8f1920b61abc28f8c4523ba491c9078f02a0b71aec53b82bd20b638444c990c09b3729945118f5f13f62c845938fd313ca390c44c86ab110e32bc5a78da9121a391c90c925923ea48147a48c4b1ab6435459286b923c226a488d86a91c461abc82b880920be2ecc7f490e5214a38ac6cd920f057a472c53a924d1ed9337e88e86b9048a1abc7af86a90a3e0d747f38cdf1ebe447472186a906ba3f9c88d88990d56221c6578b4f1b5224347239219103a49648fa92051e92312c1af86af135227ec35c8d831c462c8459291e114ca288c5938fd32122311482b880920be49947ab90d5204a0af435d8a751eca45d48e181db13ca2ecc7f490e52332468c59c50258b6e0e4c5d38e430d5e147c35c82451b0631145928b271642366c78c9025241e16ac8ee8f4299bf1ad40ed91332306337c73291c31d523e9a8bacba70d5e147c812920f23b9409612286af204a337c5cc8ccd20313f9e72188990d56221c6578b4f1b5224347239219103a49648fa92051e92312c35786a90a3e26a435c82451b063d7c5908b2523c229945118b271fa642446229033186a32d463e88cd1b36426478c92651eae43547f38a7514ee45d49234fe79eca3f9c4f281db1db62c5c91a8eec9fcf26a44fd8bb31fce46648d18b38a53f4a7c35552478d521abc7af86ad248e19e41ce8b7d16e615e475f4f6d9eda38428eeceab23b9390e7af8b730d5e1acc8bc86aa9ebb280c7ae4feb99ca4a6c7f54d65a1ba33946ba8d6524a2303c7eb851f088a3aac6c8854519b216dc2d88e43213a10847388cd117e62fc469883d518593fae7f5851f088a4184281850d1fae43746728f7506be34e4668861708de33d494b8d8f1b7a17c48e386ca9c471ac41598e229d1f3a3c8c751ff94ca1ae48ff8ee91c1e37228b2d1071ca61aaa71ec10702063ad2612ce47184943f60ed821921fa38f48b250c1a04647b291bce37246d4a4690192909eaf27ec7ab50c3a18643045a186df16d93db696191e49f8343747558dff2079399e35b8c611cce30847154f1b9c6e4a4263fc90d196631fc4c951818d5e147c8939180a3d7408c8f58a0321a23c6c90a8f6914ca3f046e44f3da1ca3c6c7de4cab94062cea5e4d1ab167d3d5e7ab8bc91c6e32aa65bcfe921aa43947de4cb1996232dc3564c2785663a227deca650d721aec53b8d411f7935be4f389fb1add3bce4438f36a15f1ab447190ae9c7f3f2c71f4c51910e422479b8c50a3e31ad40ec8ca8a3db49b45e291eca1b710ac86d4b738d6a018417881db04322dca71fd22f1c7e47c25adcddb16b53e668838f9897d743545f54fbd9eca3ef2877cf5f16223d7c0ed82f11db643ba5f5cf6517d53ef67de8dc897d72fac6e44b17962e076c17880fd21dd2d6e5ad8ef296732ce46138f3c9b932ce46e48f6c99ff33fc3564fc99f9233727a5cca11e95461e8c386be9da73b4c5c54d799af22e2a7ddcfbb0d792e665cc90b4a1d743ac75e505da0ba1aca8c4d1891ac21afa6bbcd7724393a7e74f8b8a999f333c90e4fdb9fb62e2a7d1cfa31695496e92d86bea4e349c435f51cba3962e2a65eccbd0d7d38f61268e3d1f25) (ReplayFast.packedGroup 6 0x1abc122928518e61aac65a850522a6340423a84710d5246fc80e91cb1b7a17848ed50a7a1fa03e487786b51c6e27946bf8b51239a22644fd890d1ebe233493c86b914ca09141768d0b214e3b9494191a71cb20c1c53a81e50d56221c8618fb31c8e32bc5ff8ca32016481484291cd119a243440e9098a10b443c6ad908521fa4a0c0f290a714ea091407c90ef0d6a31cc9428e3713ca47344fd8d7f18ca24343578f5f1e32080c354881d0a3e40647558c571af6389c9398993169d4216842899314461ad471b89fb13ca480c7f490e5135247aa5a4c9a92585473687e86af239a1ad407c90ee969f32bc7b18b4f1946402c90290831ab642649018b491fd23d726bfcd7f0d76362c3594d7f9afe091435c4d7f9afe1aca62bd2851f661aac88f8dff18ad35fe3548d7f1b163a6c7768c7b1afe3c0c5ca8d8b14ea3a6c77686ab058a22643579029189244041dd851f1446441471386b51c6e27944fd890d1c8e111435c82b31326221c6598f3723ea4814887929124063fa48728f55036a26a44de91ea9eab1ad46ff8f5519b22e2c8c4929d1da6431c29d8cf323012e5687e80f91afe362c74d8eed0d522e5478c8c7b0d523c0477686b50d5e1ae46c1928518e63f6c65a901c972b35fc1628f030d5e1aa4880910511323c046c58e9b1dda1ad4486918918f6360c35588871fb632d47238f37172a2f92781c6a91afe362c74d8eed18f61abc28f8f031e023bb435a8d830d563f6c65a85051f6a336424c8e8309321aac2828b8b199e12d48848d171b22475a741c4b70d6a3f6c66c86ab1716345c741834d08e211d48c08ccd1b2235e433386751bf531ee35a89e514ea389c16286b91132233493c86af0a3e38dc4fd90fd121a3d7c6c182b305da1ac44c986ab110e39647238c7b195e49b45ff900b135239a49028a23230a356c79b9257244e3fa478851d7869a475a781c0f921f93bb687e81db1dda09641788f029ddb3bb45898b169ddb3bb47af50fd944643f471b8e6713ca27ec486908d1132454446686b30d5a470c33c8887195e3df490292790d562d3c6518fe7221e356c8dac6bb0d7229947c190d5132646d47de51518d661ab48e186790d76093c35782bd22a2442473389e521fa38dc846889913f623844868f5f1c7249845119055231638ac9078c211682421494e899319661aac4438fdb1c8e32bc79b8d79169e35dc68890b114ca420c9019291196d462e35691c30cf21aec12791092316483c5ed518b921a4234359881d20ce462c8f992051bb238bc3548f1914461abc93086ad092a38e48e186790d76093c15e915114ee442473389e521fa38dc4fd851b11c23f946db8baf1fb6449466c910f1b0a356c845905318b635a435c89a91a823e0c4c991d4a563454435684950a361aac7da92b11fb63b3478c86a9073a2e641dd8ccd1fbd3b3635684950a361aac7da910524c22e2c8c4929d1d99470e35586ad23861aec21590fd211a1abc7af84450d520e747fe8e331bea3bf435c824505da31cc91c8e991d46308480a8db918ea02cc66d8c3717b2364467885b70b6a178468990331ce2454c35851c3a3863d4c12786b3057a1aac3568e7308561abc8a890fd211a146c90786a9073a2e647dc8e331dfa33dc8938d911d7e33641f08ce2a387470c3544f538d561ac473986b3057a1abc127915121fa4234356851b1ebe1aa48e1920f18423a6468991dd1ea617dc6ff4e739ce61aa2766c6ad092a3f6c76691d09ce71acc3578e6721fa1ab428d839d2386483c7398b8b092a49847e38b41217212ec25c84bd20f616cc6fb4e738d66362c87e8e371cce27944fd890d211a22644668e731ebe1abc35691c3213e3a9c7c6899319662dcc4708887195e3df490290831ab61aac5a78fcb19d2288c10186b1241e0e7453b82bd049e454428d8bad0b56363c60189a9211647e459691851f5244747a0917316ae40fc8928fe924da3c4687291ea975b38dc4868e73132632cc4438caf1efa48148418d5b0d5a16cc5d6912524063fa48728c5d1f7933a635991c31ebe1abc356909f1d4e3e344c9908d119a49e4610920f1cce279487e8e3713f623845b9890d19d216cc5d68f11240a1aac4438caf169e3f2c4d49125230a46dc7f4890d1ce632cc8418d5b1446439462e8fbc96830af412792b09f1b308410e911f1f19427e357909f18b62f9c35691c31842483c5cc839d0d660af4127915121fa423428d8f5f16821acc15e824f1ebe08748238a2321fa38dc4fd890d0d6626a473389e5119a2384846881d23163f2c44c8b731bb23df49028993230a45cc7f490e524f239a46ad8a770d5a2fec5d28cf9175a44948f54bfb8d5e427c62d86ad073a42e45f391c3241e2e6435982bd049e43f428d8b731ebe33647ef8d8f1806422c8fc8bfb165a45248299127233e30cc16982d522ca2d12823d2b121fa38dc4fd890d0d661abc4d48e6713ca2334470908d103a462c7e5889916e637647be92051ebe08744c9918522e63fa493c8e691ab6470c9078a2321ca317411090470d5a30848bb909f18b60e7485c8be717320af4127851b1d8e3ffc4c986b1121a2e945df8bad0d72320489282ed1bda408c8f691fe9fff33646c78c03211647e459691491ffe414c6198b8305a60b5402e91911cfd3b1e3588be70d5a0e7480c85ab1fbe3b1c29d92329683))) (q (q (ReplayFast.packedGroup 6 0x439462e8b751fe23c9459d91fe96eb1adc787911505f2018410c817f192e41c46c78b75250d4b0635b8a231c6e44543558e4713f6221c35e88991a0e238c2229297258224347bb8a65188611bc40490d918fa26a47eb91ef23a641744c98b3f21aa34348728d1523fd341e3578d071f6e36ac6ca86ab187a3b6489386a8987b319435c86b51f6e1aac61e86b30d6e3c3c9148d951b563c7c10c86af1d7a3c645888fa50d52449c1ce902f088a41342f88dfe987b3c3c35b8c3d19513ede35b8f0f18ca1ad410c86af1d7a3edc7758f2d2532461c355529997ce1adc78786af18ca1ad475e8fb71dd63cb435c821900c21aac94c923f1f5a353492992089f6f1adc7878be718ca1ae43558fb70d6a08643578d071d7a44e463286b91ed21aa289cd139211e3b6494d91051f1e4a0c6ce4f8f80c23e3c85d8e6d1a8e05fc883912d1dc62cbc05a8c929ed33c3c35b8f690d563edc35a82191d7a0e743598f19224633bc6038061192e3c3c35b8d8d0d6a1abc35e8b1104323c646838cfd073a11147299105224e2c5493e92b71a59394e78786b717ce2d6435a806104321abc6838e531cc63e647f78ee31842494a737c0d71cde3a4a6c6c6af1a0e36349418e950d7d363628291271b19319635c86b318ca1abc35e82bd1956389c91e842b1d7a360c7f9846b21b636ac8a086a8a27b44f45f34c65a47a1aa465586af18ca39348cb86ab19560e747518d071662468c74c8ebd252e46b46844e4d8d5e341c7268f75173a36ac94a4c6598ca360291ed23d0d654a8646692a0a47b48f435751419d7a45041ce91bf1a562fbc8ad51b393f6279491d8d5b1e7946e671b89fb1c1a46e48d98c9ea39f26a48e750cda1ca31745018a6523fe40ac866921aa39f473c6d04c0d981a3c3a78cc6b71e32346c6108ee097cf2f9c355501fa03e3c3a5f3cbe70d512c6e8f291fe962b3c3c58a8b1b18a52f9e35786ad1a0e2f9c7dc86ba97cf3c3c40e86ad0d5e341c75e8be713f62f1c4f386b71e6a238493588091e7e3ccc35e8a23121a391c7dc8a770d6626a467e8b11178a485c5b2921923e648149368f4918963e0c8738d5b14c643544438ca521a23c3c93586ad0d5e341c75e8be71e6a33f490b8b65121a238471c8d4aa1a32ecc7f490e5242a434450192c319623e7444c526d8d5e33f45e28a23121a1ac44c98cb324da3d446ad918524ae3fa479e4f9d9f4a3e748784d4b901224346a54bc78d5a1abc6838ebd17ce2f1c79a88e11e7e3ccc35e8a23121a1acc4d486b914ca33f48bc90891a823e0c44c921923e61ac44c98c51085648147a4926d221e434c8118a771ead3cd635986ad0d6a38dc4fd86b913ca1abc35e8a230d6e3af48bc90891132391c79a86bb14ee3e0c11e82bd16be4ac4466526b8d5e1ab428e8d07076a49aa7abc9fb1eae2f245f5521ba1a24484507921b1421327e91b8f3c9eef1aac72388cd121a3bcc9094da19b4244847bb8c9f1ef6313c6e44ed19e4a3b426efd2c320553b464f392c323de48ac8908ed11bbd3d668d58f589faf4a0c3598c271fae4374672851f088a45e47558f0f043a3c7c124823d048e35d47d992511aca3fac8898d1b24d23f0481e872d0c2e3fdc8938c311f2e438a8efd28323bd44569418ce498ff4a0c63f502ba50640aa63cd28318f136569418d9499fb4a0c67e5125a50640f2656d283195a1afa8d1d2831fad3af69418ebc96bf4a0c5af5187a506461a79ad2831e694a6e941929a973b4a0c5ce4e9fa5063a7a8b6d28322d949569419254a4b74a0c92d4ef7a5063bda6cfd2831b3d2f1e9418bc699af4a0c66b4eeba50635d2777d2831dde1afa669d28319a548269419208a4e34a0c93852c1a5064b0265ed283197944e69419138a2474a0c89150e1a5064382796d2831e5941e69419078a0c34a0c8304e4da50639325acd28316b1364e9418d929abb4a0c6ae4d25a5063492695d2831a5534c69418d30a47f4a0c91f4daba50636aa914d2832451409e9419026a43b4a0c90e4f69a50618c435f5299a5064a62683d2831a0d32ae94190dca32f4a0c8cb4ceba50633aa93dd28324f5488e9118c30a5074a0c35b523b8d6a27949019236967f27ec59f4f599eb235ba6efcc5d242938fe46686ad11c6365c71f5089a112377c8804b3f967e48ec7f44d159a2a32aa90ad2151ed23bac6e44c4f989e468a941d2830d79314644390890d563cdc6288e399c724494723911498a323346284f9f9f3e2262941c6b325061aec87e83091a161ae2941c6b905da4a0c0ed86b5241e1aac8e68d7f18ca1abc8538b8b196a14145d08ed32506076c35a91cd0d5e429c65a8ba119b22e2c35c8245241e1aac6bf8c65190617442ea86a90a3e442428f86ab0a0a32d45c586b51752472c8ee865d0bc2447c6a18e25096a454a884d1bf2212199c33a8f0b1a863a9c5d28cd09da735e4769871d0cbe197429e853b0d523f0c28f8dbd23ba17846a1915319a2104c7904ba5a18e3ed25d0c6af0d56429c35c8245239a35fc6328ba1174a3f6c5c88d090d51429e53286b92506076c35a8e3713ca473444c8887195e1aac7238bff2326429c51189fb21fa24347af88cd1a16328c8058b89240a42bc8878d5b21aa207492c921320ea3fa487291ff16924792941d0fd25061ae2853c6b9214e2e2c87e80f921de1ad46bf8d0318ca) (ReplayFast.packedGroup 6 0x3ec482f9101043201848568dfca51b1adc7878be714463eec8bc8899103a419c7468eab0d52243471b8ee516e227ec466913d251a402c651806105e648144f28f291f6232b4913910f1ab646d2880ca231c6e46ca7ddceab0d7608f47dd4eab8d5e1aac3548eab0d6a147c880927b24aa0eec1dc916ca2031adc7878a2322f23aac35a890d220222648c988cd2016481465186a91b3e20244f2851f1c8e27ec40e91151a0e221c94f821d2236443c358899320d24934901923b13524b0c86651159d561ad465591150d5245e486a921d239632d494b50d5944645e444c8eab0d6a44046d491931c8e3bcc8fa890d240a3d2440e89fb14ca38dc4f288cd253e443c6ad90d520ea233475586b5195644544868e470d52147c9098c651e3242f283ad075246e43949128b1a9d571adc78786a90d7a0864755824703b205e47f1911500c20be48f881f7195645fa755cf0f0d6e086435491790a3e11147558d9718763ecc65590a307760ee4893902719d6435c68d9124a1471adc78791791b2e30ec7d9881d195644048c9890d0d52367c10c84450a3e495469888cd2146441c70982f919464a7c8978ee3221e340c9608cd30b6e477c1fc8d931c6930ee5f384450d52147c61d91271a6203d48b351278d520eec1dc912720f2409c6c98595222a3baa6cbc6b717ce3c3c51182190d5245e428f84451d56391c35e889913ce365c4868b5910124a248808c49205230ec5a98b51110e3bcc8b391f51dee34c490291a320663d244fd82f9119a3a3c8c78b6f19722e9c88d881d253e31e48598e4f249a26a46578d5b23de43948f68c5d23fd4a2678786b717ce1aa46cb8b5913ce0864222851f1f66018417c91a325121adc7878be714461aa41dd83b9204e45e444c8fb3103a3a346d4906713ce468c466900b21463d24443925905f2018488a89fb0a3e11147558e47121a30948878d25173e33ac86b8cd314ca26a47278d03176640dc8308c0d20563bac9618f692425349635b8f0f13ce3ecc8d191790d520eec88a82190a3e449c6928c2f0a8a447c5e552899a62441c9448b29198a2d6a8d1ca2322f2226440e8e8d1b52376435491a3222a27ec28f84451d56391c93d925b24aa31fc65e8d5d121a20241ce83df07a6238c73e8fa319a220bc53288871de626a47cf9205221e2ecc6468dde9b2f1adc7878d971f66311410c84450d52147c03082f9165e1adc7878be705f201846cb8fb30d52303c91f9197224e40dc6818cd2a32f1adc78786a907760ee481391791b2e3ecc8d19115088a147c91f9127084e41848cb8c0d1b0e348c2358d45218e11d469e8d5522852cbe92a923f1a622f9c7879255220e142c81b8b2f251a3b8c68180b51bb63fbc6698c371a36488a607c6a907760ee48139179222a111428f8d5d181a0e4c1ef8d551b0e303c6f8523f8d6e3c3c8bc8fb3222a0864354851f173e48fc2a28c2f223e2f2a6cbcf0f17ce288c62291791c8e1aa435e88990492365c35b8f0f1876086435491790a3e1114755927b0a0a3ed493891871c4a0eec1dc9127181a346c8138d931aaa361c65a91150a8a339c6878eef1dd5365e4668d9705f2420407a80b3235e49e4443918f14ea3b0465c8ff11e6e30944868b592202047481c91f51ff6328c40488e31eee443c40e8c9d21b23d648d589a91da1311622286a90a3e311435b8be71e1e30ec10c806105f203d464b91671b26449c6984c459e1e1adc0bf8c45043245e43548fb31b02389c684839300c20be47628c971e5a447c6774d5d9e1e1adc10c86a90a3e49ec7da8d5d181a346c63551798d7a1aac35791790d720b1478b51f19e1e47c435b4f1797ce3c3c35b8f170d6a2c447378d80995f32bc7b18ca1201648145d98fe92456283c50892c31a923a047874ce78d6e1514673529d8d6e1af411e914f057a1ad490e8cab200a4a747ed8cb51af145b6813916c9f3f484c7cf8cb0a25f44bc5f34c658d7a45e444c8c651eed341e4f28d071132233493c9147121a481476b9171220242bc8878fd724063c6c7bb8a2313ca3e5491590e518ba2c6e5118b1a9faf27946838899119a49e48a3890d240a3b5c8b89101215e443c35e89930d523ddc83a8f1b1fae279453a922523c93f5e15e86b71fae1af28f2ca232456439462e91e5242930be7878b1117ce1aac3578445185e2f9c78786ab0d7a1abc2228d0711323b5c4669279228e365c4718887195e391c5ff8fcb20e63d2461b8d250d522074822922f221e4b0475589e7121a3ddc5ac880920ea35bc6bd8bab08de334463e89a9223a3c945ba91fc9e4b288c96186ab1c8e221c64e8f25167e44848728c5d23fd30be6ed8c2f22ce34c435490338776349440e90329af71adc7878a231af6279c88a89fb043244ec7278c351fd2150c8728d8f18ba17048388181132638348e750338d6e2f9c7878a231b2e341c44c88cd24f2451c4718887195e1aac7238bff1f9641cc76b8f49208a48bc88792c113ce3ddc83a8d6f16b2202448684451d5635ec88a89fb04322dbc8198bab0a86393c90b8d8f1fd232742e090e520e231740c0899318ee3682819cbe714463c3c5b78d971a0e22644669279228e238c4438caf0d56391c5ff8fcb20e63b5c7a49045245e443c35e92c113ce41d46b78809088a3aac4fd9033186a26a46688c7d23de4b0c88e8b3f1406)) (q (ReplayFast.packedGroup 5 0x3b9435a82bd184e264c8bc8899103a3a346d4890d1966419c3558e471de647d490290830d522d644048e2105f201848f889e716e24a849018d6f1fe204d405a90b7231e44bc181830d1f66054459a4ff194463c3c8bc86ab1c8e221c75588991fe249347068b3f1e793b965f386b71e1e3b9407a917911321abc40e8e8d1b52419c75586bb229e1aa44868cab057a08f45b88c271b02264c35588871de632cc7238b5923ea2024902908320be42840c58ddb1f662ca471b8be5910e1aac7468be5254247f49564e3794461adc7878e372366086417c901f1c7a3a9282fca2317ce1adc787917911323a346d48cb32106202407a8e371d561aec1478ff120be434c8d991b904320184825924d1bb63ecc0828b291d693b965f3917911321abc40e8eab229e1aa428f890d19562dc477291071a621aac4438ef3076a391c40491fd1e1e1adc5f3917911321abc40e8e8d1b52419c77286ab1c8e3bcc8fa890d240a3d24354851f1d561aec8a791071a62335c0a882bd047a2dc488790d91eee04247108c2722ee4a744c9822f206a288c71b86bb2366407c90550d9944624348bc8899103a419c3558e471d1a3bcc8fa92051b523d248878eab0d760af411e90d92372309c4c951fd9e1e3a3482f8be5105e47f475e839d07ae301a7bbcf0f0d5e0ed440486ab1c8e221c4868899249a3ddc41791fd073a0f5c2d990e09dcb2f9c35b8f0f22f22264357881d1d1a3aac35d914f0d52243411e8b711dca3c3c35786a90a3e45dc7548e2b24aa1aaa715cf0f0d6e243440e906722ee08b47158c21228e48149068dd89dcb3b94117830d216e3fc4656929d119a3ca49138f0f0d6e2f9c511890d0d5e207474690671d561aec8a7929d119a402c9028ca3221e2dc411e90b71fe238ac71b8f831bb2264c6108d7323653b965f386b71e1e288c8bc8899103a3a346d490670d52243471b8ee51d562dc44fd8fbb251a2c7c7948ff1195a47d49028f49227a2f9c35b8f0f22f22264357881d1d1a36a4833928d1e521aa47558b71163e3fc465691f5121a48147a486bb229e147c92d8f8310121aac44389930a0a417c8418ef7234a440289ec8cd227a489c030910f13ca356c8da529d8d52147c75586bb0d56141477b8d73253937665119179113220747468dd9121a3d343548cad1c7e443c75586bb1f063ddc4c990d923714a365f38f0f1f7645e444c86af103a3a346d490671d561aec8a786a90a3e243415e823d16e24a345c5925b18fe3a247c186ab110e3bcc65a8db713263d2c72385051fb6481477b90831f620a2c181913f172601745a681fb1c323a7a7d8c6b717ce3c3c4048ee5206a) (ReplayFast.packedGroup 2 0x1acc35c86bd1e1e1adc5f38a2313f63aac35d917911322dc411e82bd1dca1ad44f382190d5e2434354851f229e207474690671b52309c80289930d563bcc6598e4716b247d440492052106388465a91871fb63cb47278be5252246d2710cbe70d6e3c3c75586bb047a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x41004804000000080000000000004000000004004000420100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x41004804000000080000000000004000000004004000420100040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x41004804000000080000000000004000000004004000420100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 53, 58, 74, 86, 122, 175, 206, 215, 218, 228, 234] 0x41004804000000080000000000004000000004004000420100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
