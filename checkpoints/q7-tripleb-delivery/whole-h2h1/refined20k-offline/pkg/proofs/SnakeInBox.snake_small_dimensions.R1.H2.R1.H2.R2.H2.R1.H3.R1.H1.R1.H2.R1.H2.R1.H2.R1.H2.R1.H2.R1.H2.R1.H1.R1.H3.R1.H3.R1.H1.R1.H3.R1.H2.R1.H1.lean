import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61dc3a873) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1da394668c5)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe65c5388)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x121892)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x101dfc260)) (leaf 0x1101d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1cc2a835) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbdd742e6)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x14e29451883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf4de2258)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de39c6786f)) (.fork (leaf 0x10f18d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdbdb024a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2b44682d) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x10d613266)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 3 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec39853) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb4d62234)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b62744d88b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xed5d3254)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3945686d)) (.fork (leaf 0x1922a444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd45a1246)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x15a29416825)) (.fork (leaf 0x1762b45582b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x107607262)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c728a9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11f80e)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x79072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xfbdf03de)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee3cc71873)) (.fork (leaf 0x12223c46889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe0dba24c)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be36c4f89b)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x111e1c436)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 13 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61dc39863) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xb0d5a2b2)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722644a889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe95cb252)) (leaf 0x38c3986b0ce19031c43046)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da3ac668ad)) (.fork (leaf 0x18622c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd0d9a244)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x103e003fe)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xee1cc33837) (leaf 0x13c848))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x11e80c)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x5602c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf8dea25a)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023c4778d1)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x143856))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x12689c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x10fe18268)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13a844))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xb8d6a236)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf0dda256)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15a2744688b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x10a60d418)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d239464869)) (.fork (leaf 0x102a03) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x120810)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x12620c09803)) (.fork (leaf 0x16e2bc53827) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfedf63ea)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13625449883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe3dc024e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x17a2ec568ab)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x114e22442)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(prev h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e61d439853) (leaf 0x1378be))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c728e3)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13225c4a889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xe7dc8250)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x2022043c861) (leaf 0x13766727e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xced96242)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a452889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x102dfe3fa)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de3a473867)) (.fork (leaf 0xf21dc39867) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbfd782ee)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12d8aa)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1101ef)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xdcdb224a)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023c440871)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x10e615266)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d639c71863)) (.fork (leaf 0x1e61cc29833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xb6d66234)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17627c4d88b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xeedd63aa)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e23bc758af)) (.fork (leaf 0x15623c45883) (leaf 0x13be704de))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x620bc1682b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x10960b414)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2bc538a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12f82e)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16224446889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x101147) (leaf 0xe2dbe24e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x17e2dc578a7)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x113e2043e)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 17 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61cc31853) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb2d5e2ba)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1478de))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xeb5cf252)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13224444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd259d338)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x106a0b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc357f2fc)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xfadee25c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10d18f) (leaf 0x144e82502))) (.fork (.fork (leaf 0x10c145) (leaf 0xdfdb824c)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2c45782f) (leaf 0x63e))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x110e1a432)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 13 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(finish h)⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 27 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ea394628a5)) (.fork (leaf 0xf21d439855) (leaf 0x125643484))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xbbd702de)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x12c828)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xd9dac248)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x20230440841)) (.fork (leaf 0x1da2b4558a5) (leaf 0x15687c))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x1338b6)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1021fc3d877) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xcad8e240)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1322240c809)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xffdf83ee)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd212422809) (leaf 0x128820)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x1368bc)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x116a2b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be35c678c7)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xde14427847) (leaf 0xe75c7250)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x2022043f871) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xcdd94242)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1025fd3f8)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf21d42a835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11d88a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023fc70881)) (.fork (leaf 0x15629c51883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf5de4258)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e2444788b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x9611421803) (leaf 0xdc5b124a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x10de14266)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x1398c2))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xb5d64234)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17627c4d893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xee5d5254)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13623445883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd55a3246)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xde19c17827)) (.fork (leaf 0x1762bc558a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x108e0a264)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xc658523e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xfcdf225c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e638c59873)) (.fork (leaf 0x16224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x12789e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da394568a5)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11361f26a)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61dc39853) (leaf 0x138840))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xb1d5c2b6)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22e44c889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea5cd252)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e23b4728cd)) (.fork (leaf 0x18624c41803) (leaf 0x140850))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd1d9c244)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1318b2)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc33837) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x5b036)) (.fork (leaf 0x16a2b4548a5) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12e82c)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023c4748d1)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x144681286))) (.fork (.fork (leaf 0x103145) (leaf 0xdf5b724c)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2c45788f) (leaf 0x2bd))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x110619430)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 27 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124e42274))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xb9d6c236)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x10ea1b)) (.fork (leaf 0x17a2744681d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf1ddc256)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19a2744888d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd8daa248)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021f43d83d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc9d8c240)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xff5f73ec)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2644a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe45c124e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x17e2ec578ab)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x108a0f) (leaf 0x115623444)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d639c728e3)) (.fork (leaf 0xf61dc39833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x129822)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3ac728cd)) (.fork (leaf 0x12622c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x122814)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22e454889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1035ff3fc)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1dc39867) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc0d7a2f2)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf7de825a)) (leaf 0x1de37c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1161ef)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdd5b324a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023f44087d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b5))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x134838)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xb7d68236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12b8a6)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23bc678af)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x124818)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x109e0c416)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfe1ec3583b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xc7d8830e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xfe5f525e)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1a22c448889) (leaf 0x148689510))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe35bf24e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee39c5b8a7)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x114621440)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d639471863)) (.fork (leaf 0x1e61ec39863) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x11a804)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b62744d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12a8a4)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19224444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x123816)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x14227c1081f)) (.fork (leaf 0x1762b45588b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x106605262)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e434859) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc4581300)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x72064)) (.fork (leaf 0x1ca2b452825) (leaf 0x14c868))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x11218f) (leaf 0x145683504))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe05b924c)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c4e89b)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x11161b434)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d439855) (leaf 0x126645274))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbcd722e2)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x12589a)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xde1ac2784b)) (.fork (leaf 0x15a2944682d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x10ce12266)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xcbd9031e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19222424809)) (.fork (leaf 0x1131a7) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x130830)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e2644b893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe5dc4250)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x17e2ec5b8b3)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x11762726c)) (leaf 0x1be36c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be35c6785f)) (.fork (leaf 0xf61d439853) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3946a8c5)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe6dc6250)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2022043f879) (leaf 0x13666527e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xcd593242)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22a453889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1025fd260)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ea1d439835) (leaf 0x13b846))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11d80a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c629451883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf55e3258)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15e2444788b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xdbdb035e)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x10d613424)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e61ec39833) (leaf 0x139842))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb5563234)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x148860))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeddd4254)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x11e23445883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd4da2246)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62b45588b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1328b4)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c72869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x11f88e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfc5f13e0)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14224447889) (leaf 0x146685286))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xe0dba372)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x17a2d4568a5)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13583a)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 13 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce394718a3)) (.fork (leaf 0xee1cc29833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xb155b2b4)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b22644a889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe9dcc252)) (leaf 0x1111c7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14624c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xd159b244)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc568ab) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x131832)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x11e88c)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x5702e)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf95eb25a)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023c4778b1)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1438d6))) (.fork (.fork (leaf 0x102145) (leaf 0xdedb624c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3345688d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x2bb))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x110619268)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 16 4 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e63ac71863)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xb956b236)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de3ac738af)) (.fork (leaf 0x19a2b44688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x10813f) (leaf 0xd85a9248)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x10ae0e264)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d239454869)) (.fork (leaf 0x104a07) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x120890)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xff5f725e)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe3dc037e)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3ac568ab)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x11562326a)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846e8d9)) (.fork (leaf 0xf61dc39853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3ac728e3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722644b889) (leaf 0x14685c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe7dc838e)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x20220438861) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xcf597242)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xba1540e815)) (.fork (leaf 0x1722c454889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1035ff260)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf21dc39837) (leaf 0x12964b276))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc05792f0)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x85)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf75e725a)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x114a27)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdcdb2362)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b3))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x10e615428)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12263d272))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x11b806)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12b826)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23bc738af)) (.fork (leaf 0x15626c45883) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x109e0c264)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x12f8ae)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224446889) (leaf 0x148689288))) (.fork (.fork (leaf 0x104147) (leaf 0xe2dbe37a)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de39c578a7)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11462126a)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 25 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61cc31833) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb355f2bc)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1762744d893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12a824)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15224444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xd2d9e33a)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1422741081d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x105e04406)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43b839) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc3d802fe)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x6b056)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfb5ef25c)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee3d479873)) (.fork (leaf 0x11018f) (leaf 0x145683286))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdfdb836e)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x17a2ec4e89b)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11161b268)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21d439835) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbc5712e0)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14a864))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12c8a8)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de3ac678af)) (.fork (leaf 0x19a2b44680d) (leaf 0x142854))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x12581a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xde19c27847)) (.fork (leaf 0x17a2b45288d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x10c611266)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xcb58f240)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x15222414809)) (.fork (leaf 0x1111a7) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1005f93f0)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14585a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1288a0)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x17a2ec5a8b3)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x116e2626c)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023846f8dd)) (.fork (leaf 0x1e61d439863) (leaf 0x13783e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee39c6b8c7)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe75c738c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2022043e879) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xce595242)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xde13c1780f)) (.fork (leaf 0x1722a452889) (leaf 0x150870))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x102dfe260)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1d42a835) (leaf 0x128649276))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbf57723a)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023fc60881)) (.fork (leaf 0x1c629c51883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12d82a)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x19e27c4888f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xdc5b1360)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xf61cc35863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x10de14426)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x12163b272))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xb6565234)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x112a23)) (.fork (leaf 0x1b627c4d893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee5d53a8)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13623c45883) (leaf 0x13be70280))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd5da4246)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62bc558a3) (leaf 0x154878))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x10960b264)) (leaf 0x1be35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x104139) (leaf 0xc6d8623e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xfcdf23e2)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x144858))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xe25bd24e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3945a8a5)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x113e2026a)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 14 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61dc39833) (leaf 0x1388c0))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xb255d2b8)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x14785e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xeadce252)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x18628c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xd1d9c336)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x152874))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x105603262)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xc357f23c)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x6704e)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023c4688b1)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x144e82286))) (.fork (.fork (leaf 0x105145) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2fc588af) (leaf 0x2bf))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x110e1a268)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 27 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d2394628a5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x125643274))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xba56d236)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x110a1f)) (.fork (leaf 0x1ba2744681d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf25dd256)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd95ab248)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1722dc1c837)) (.fork (leaf 0x15a2ac5288d) (leaf 0x185703604))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x133836)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xca58d240)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x12222408809)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xffdf825e)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe45c1380)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de3ac578ab)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x13683c)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1de3ac738e3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422644a889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1298a2)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14622c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x122894)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xea1541a815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x151872))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x103e00260)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc157b2f4)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x87)) (.fork (leaf 0x16a2b4528a3) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf85e925a)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023c4778e9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b7))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1348b8)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12363f272))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb8569236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x149862))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf05d9256)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19a2444688b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x124898)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15587a))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x10a60d264)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f23a472869)) (.fork (leaf 0xf61cc3583b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xfedf625e)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x12e25449883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe35bf37c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1622bc568ab)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x114e2226a)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61cc29833) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb4561234)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762744d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xecdd2254)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da394668ad)) (.fork (leaf 0x19226444809) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x123896)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x7a0d416825)) (.fork (leaf 0x1d62ec568ab) (leaf 0x153876))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x106e06262)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e42c839) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc4d82302)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x73066)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x11518f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe05b9370)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x17e2ec4f89b)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x111e1c268)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 13 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1d439835) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbd5732e4)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023fc778bf)) (.fork (leaf 0x14227c4e821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf45e1258)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1de39c678af)) (.fork (leaf 0x10e18d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xdb5af24a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2f45688d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x10ce12422)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x121812)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a453889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1308b0)) (leaf 0x3a03c0700d119c32048050)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe65c5250)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11762744c)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12862cb8886838f071c4a942e785ce0e0e1c1895e893f25442e289ef0b851276487891312d9126e0a583df0391126637c88fd1079125e2cf86ac892b1fdc3eb44938da21aa2248c8910b2e22ec440448f92ae0c5c4dd8312862f0c5c4ab448d8c762582245c55d12b9024604889550a0e256a243c9510d7e167c2434489885e2582049c95512b6141c049448792a212e444885c4890b254c0a583df06d9120e4a884b70c0e1732119c7a904661eb223fc9551232198a23ec14b071511ee0e0895288f323ec451893c88eb021c14280d288d720ac41682c488c31d9c3b082c888bf24544b0445d8fe61fe44b644558f6a115222dc7e10fb625b222ac7b90591114e4aa8451011e08ea227c10102060b1a225c955048a269c120443f811e255448c895a88770cbc19682c2885337246ec436f86de30ba213c36f185910961b78c2a88330dbc614441786de309a17fc2ff1689105617f8b4288230bfc5a0440985fe2cfa200c2ff1679053e0a78b3687ff053c59a43fd829e2cca1fdc14f16610fe60a78b2e82a3054458c43f782a22c5a1f8c15116290f8e0a88b1287b7054458843d980162c221b5c36b156d0f4e1b58ab487830dac55943bf86d62ac2198c33115290cee19d8a84877b0cec5414349869229da185c34914e90c165338305061629621dac30514a90b9e4a682e685a325241684131929204c2049c94d012500e64a480388757257c48a870b109d0e863fb87cc8737180c2aa85ca870b310c62283838e1e256a1b7cc23000230921b6c1bd12a5054e4a6814d02a50d9e45988b112a60cd60288956866701f403a430d905e20c41624151961a0bbc587414f96562cb40a6c14d0ae215cc4aa815112bd05364a9814d029e25542ba895e86132c6c4d08b1c85ff2ce41798b3a85fb2bec57c899b15a1002e55e800b06d20dac57a82fd154e2adc564800b06d60cc457a82fd15ee2b7456f8ad1158a2ad41b68aa485fb2b9454e8993153d002e1b7838306d62ae41b48aab06ce2a6c19d8a8b066a0bfc184830d06660bf40058dd71baa286a005c00b14510bf617e8a3686670ccc520430d861a293a184c30914bd0bfe17f8a6e866b0cd453e4383959a2af21b7c36b06d20cc45708ae315a22af45648ab715520db654a8a8d131a2a3a182c30514860b2c5224305860a291a1b5caad05e22aba1b4c33106ce2a62198c36906d60cc4185830514d229ac5318a5714b2294c52381bb14890dae1a48a7886d30cec543436786ce0d2419a8a7a86cf0cec544434994e2000c539433b94fe0bb4540433585fe0cc453642ff86120bfc52e4309861a0c24526430d86660c3451f433386660cd46ea8dd314310cd60058a2686670bf451a433185fe0c2c52d42ff86120bfc5254309861a0c2451e430d861a0cc46e98dd1142d0cc60058a24861b0bf4519430b85fe0c1452442ff86120bfc51d430986120c2c6e88dcf14290c2e0058a2286130bf4518430585fe28e418283091b9a372c50843098016287a182c2fd14590bfe17f83051b9e373450943058016288217fca2f05fb2534515400b92922872004c009139e002a17dc009139a002a17cc0091396002a17bc0091392002a17ac0091386002a003c0091372002a002c00512fa001a179c00512f6001a178c00512f2001a001c00512ee001a000c00112ea000a177c00112e6000a176c00112e2000a165c00112de000a164c94f129625a2163c94d1292259a162c94b129e2592161c949129a258a15fc93b00150af649c800a857724c400542b9925a002a15bc92900150ace46b800a8563234c005428f900e002a13dc727000d09ae392800684ab1c8c00342538e42001a123c71f000d08de38d800684671c6400342318e2a001a115c6e1001508a636e800a844b162400342178a26001a10ac511000d083e287800683f7143400341f98a12001a0f4c4eb000d0796274800683bb139c00341d589ca001a0ddc4a3000506e600384a100090696003849f00090686003849b0009066600384990009061e00184950001060e0018491000105a6001848d0001059e00484890015059600484870015058e00484830015058622f800882bf0ff4004415d87f200220adc36f001105661b5800882af0d9c004412385fe0012090c2fb0009047e17c8004823b0bdc002411b85ea001208bc2f3000904461788004821f0bbc00240f385da0012075c2c9000103a6162800081cf0b0c00040e3857e0022070c2bd0011037e15d800881bb0adc00440db82d20012065c1670009031e0b28004818b058c00240bd82c2001205cc15f000902ce0ae80048153056c00240a782b20012052c1570009028e08f800081430474000409f8236000204ec0a90009026e053800481330294002409781460012039c0a1000901c604f800480df0274002406d81360012035c0990009019e04b800480cb01cc000406380da0002030c0670009017e032800480bb018c002405b80c2001202cc05f0009015e02e80048087016c002403d80b20012016c057000900ae0168000805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x14ec29844e185de138228dc955027e146a21ac91512be246448d847d12a90e6e1cd89508363017401e80fe835f25440d7899f036110be4b08435136a10ba26cc4d901f908ce119895a81570bc4055442b8856258233dc43512c10e2e1c5895e8cd719ac4aa46678cce2552334c66912a919963328954800f001c37145ff8bfe254a2e6c5cd12a10cfe19f89588cf30004373466d90a2257a331c85712bd1986429895e85f30be4499465f909e257a32ec85512bd196e3aa895688ef0bec23b46558f62256a166c001059919463ae89568c9f0bbc092433d867a25621a0c34112b10d0e1a18958868f0d1c4ac4345868a25622c7c2f30b1d19361768074805f0b2c01741c38386254a1c6c38d12bd0e561ca895e87270e4c4af43918722257a0b5c2f302d506fe0df8952836b06d44a8463f835e2542034c00300d106ae0d589508c6b06c44a8454985de152211fc23f12a909061208954847b08f44aa42c1800e0b02121c24312a90c4618889568c6721044ae4631908625722e4c5c912a1170e2e189508c4f172c4a845c58b8a2542310c84512b9187e17d893c86330c644ab430f861e255a30ac7ad12b518063d4895a8bfb23b44b040098012250a2fdc8e712c117e641d895c8be723bc4b044f391d6258225dc8e912c110b6216896089030bb4279439f801212021ccc399073e25aa1f8c9510b2e22442e443c192a2182444c85c8806f00dc25d895086930fc41a48b0315f6042457c43498be60f0455e834915ae2afc1df81c10aee0ef41858583076a29444c08a528be70f045688ad506922af22f7c1ef05460a022f4cbf905262fda2f3cce709ee33a22f2c6a713ea1aaa0d6c1ad12a1178e1808303058517864a98181028a0db2265cb7d0c162dfa24cc49912b9126e0308043093512b616584cb0959177602f82c68ba322cc43e45838b0629922bcc5791b39173e2bc8d9a87830f0457745778aee2a420e0c1c11541171e6bf8d810b820fb44af45c19afe22d46c045bf979a19e45e745bd99ce1eec67445bb979a19fc5e744fd841a13f429e80f68b731f9c3e745b78c2207ac1648005058d16d6604820d180d16b65ed8bdd179a2f3c5e089b71771168e64a8769192d166e33189548b23033c4ca80cc8b1b1b4435243e78d6e1a9a1f0c3e712ae23041f0895e8b17052c1c945898142027c1b641c5838a254a2c3c149028e255436589528b0b246448d84cf92aa092412144c587ca05cc1e642af89661cd2106c2af0daa254a105c20d04160b0a245c4c512c10f664a9856f099d0e3e097850c86d30d4c3dd8958862b0c544ab43318b6216cc1624309871e257a17fc2cb095904be097848b12a10546446881d0a99053e64a832b192d002e184858505fe053c19d8b2902a2002c55e8331158a0f6417e8ad880170f6417e836915ba2bcc0058b0a8b0b15d45a9430996ce2d942c28b5506122d5a2c2c33b164a0ffc20a83f78aea2d4219dc3f70b0a0f04579833b06d22b7a2c2cb0707822bb45728b0515f6267457c43c186762b6c55e8349860a2b0219dc30506622b1a182c3c10b0a161c19d83490b060c122c3c577152516160e08aa28b0729840298a628b0330540038c168aff31440028c528afb346427e8d168af735dc4498d788af325746cc84431b2d0f4e6dc82fb1b750dae6e080091b850da61988acb06d607041b48aa686630f4c2bc8577066115e60e08aa48aef2a340448a8e8aeb2d1c2da8b48870b256c2ba8c4518860e14172895e8aeb255c621870d188915ce1268081043d08ee11d89548ae325542b786cb0cd5098e4a981cf008a11ea11bcbcd04c62f3a0e0ca9d01222a7a0dec953037a029c0e0423192ba08dc118883a873b35741ce8d5e8ac707b44b54245848a25522b0c06700da08722afc09d012e08722a6c87f13ee22122a5c44312b910c621889608a8f258448a882311cd151640c881b0589150e2e389508a83013418744439202110c4b042938d860a4c4a8453b931e0882299c95102e606ce4a8812d039606ca298c24b025a088a297c445049e087a296c539052e034a02ac1f300e9014e02a805312a502d605a80b7058514ae1c0837f058514a64ab8315130a0c62293c7730efa0b22292c9590df21f7c47e851e8a4725643ca8a030f2d14864af80a901b60e4228fc79312b1147641e895c8a37092c1214519847609040548517849a0b1a28ac087019d144e14282970d4d14466ae88631abd143e446887e8a1b08744c48220899f17e44a9405580aa133c4ab450b81fe0b24002844e8a13186430e896c8a0f254c4ab84cd07ca12f418781bd021e029c16344ff8d9a18ec35544fd8ffa256a27bc7c90f860b22278c9a3038513be3d5895a89db209c41282c486270c4c4ab44eb97062e62274cbcd04a22f3a273c79912b113963d889d90f5d138e4a981c7134a11ea270c5510a91137e4af891508d6214a26ecd8705ee362226dc707109d13664c880f889af32dc66644d59a460bd469244c99b461322269c2a701f110ce4e0843289a319b44aa44cd92ae0f9418944a7894e36b2264c4a71b55131e42e885b12d9131621a89b30855130637d895c897f255c1f28314894718ac2a443f59242128a0aac3f502a912f64a983e508f512ae302860912d912a64a885d50bc2171a253cda705f236a2252c6450c860b12251c56f0cc5)) (q (ReplayFast.packedGroup 6 0x35744398d5e80af034c02b80ce8f1f2df40e98b7e8f1b257c18489bb07251e2e4a885550c2e189a3c4cd3f1aa11e1e34382c883ab07544a9478596fa18445bf478397462eaa3c0cbcd0d0e2f3a28fc89110fd085e27382170a3d0fbe1f789528eff0234055477b98621304619475f922a115c4af45ff9a161c9468643d98caa07ec30041d58ade22cc1ec81d50bfd19c6338877a8e77274c39d411992aa19cc3af411395f62be40898119058d1df62a482c48ef719dc4b6477999be33ca03bc0770c990b8e17182cc8dff255c4ad86ff0caa095432841e58b8a0794313436986d20b1a3bbcd7f07de36021ccc399058d1dd633a82c88ee72eac5e047718c36170a27dc4fb0f35188633a85010cd1089628e82250c4112be25782fe8edf25542b286730cd51db644686f903d31cd40f4873c8ed7110421647678d7e1d623b2c23f134609023b1c2c50b4a0bfa3afc5670cd51d7645b80088eb71adc3acc5930d611d5e32287530ea212922d4c6a513e21aaa2d2c5a90b4a0b123aac1790585131e4ae896d098e225c31947538b3a1664162475189660bfa3a6c0330a290df6419896106fa20a44af471d8256051c32744f992b213e4486871c89c31664270471d92b21be438e463192ba188431886f50ab20b22129c63104a614723a5c7dd0fca131a3a4c6ef0cf11d1e35b859f0d611d0e26889ed0cd1110e42f886105910dde1bb837112ba23fc25d4407880e110a278c95309e211ea3a0c4410887110c25d472d8b3e223c44345158522145214dc28905361aaa395c37b06f20b0a0d6c1ab135206b2394c1cb039e0b1a393c2a1051205bc140444388862572392c35f0fe22562391c9d1006e1fa43ef80cf0e43021c4ac471f903e20841624201840204ac10d471d92b21f7c28f46c58b261adc35644798b521a9217dc7e505f61b1423c40d181ae262c068471b8106034a34fcd3d1aa51a6669e8d4e883334cc68784188d2f33ac67e469399823372348ccc119ad1a3e64d8cae8d1731bc642458198de322a2bfc5810afd1a165e98be68d032f4c5f6467f88e62ef233ecba7177916de5d38bc288e311c45cc43db87b62dd22c1cb5b16e915ee1ed8b6e8af32d6c5b74577882e1a64676441787f61a5c66c43fb87f61a4c66143fb877a1a4465843bd870a1a3c64e4385870a1a2c6434385870a0ef41fd841718710e161c28c70877b15d41de868517fd15d62b5868117d115ae251867f17a9128e239867d177d11ce2398583175111ce238857b173511c62008575170910061ed840116e10cce176801308760cca1edc3f907b62d7222cc18502e6062c1f38950885318340f185b6856b169440982ef0ad6154c2514137856a04da16bc45905ad04d622c813485d711cc175426788e6099a169c47105a50c16182869e86170c14574830b0aee2c021fcc30507f210a457544dd89ba15e234dc69b0af11c666ad8d6a8e2f35646b547159ab635a2389cd591ad11c4669c8d488e1f34e46a347059a0e109a381cce519f11bee6718cf88de7339467b46f199c633da376ccb7199d1b9e65c8cce8dcb324465346e39926329a370cc9319511b7e2088c7a8b6b16d463e436f97e60dba36ecbf506dd1b6e5e58bde8db32f245ef46d597962f82351cba11765002e0058b908d43002c5c7469f95d20fe2182c69f060a2b0a34fcabf15ad0dae6d8836a882b36bc1b543ff9b6236d21fbcdaf1b690cee19d8b78876b0cec5bb400b8676002c5bd4349876a2d7a19dc69f07ee10541ff834906762c9a34fc3b516c51a761da8b6086d736cc1b544a79b4a129a2bccd950af1173e6c985ce89bb35d426e469b9ae6137228ccd710a3115f66b78518884f345421344259a26109226acd1109aa15f468e44d589aa34a234cccd50d2f32fc349ccad0d233264347cc830d170e146364411987e10422dacc410821102661e840887fb30ec1fe457f986e0fea1c2c4170b6a15fc61a8385188d15fe2bf8c548b6b317c630436f980a0dba1f1cc0307c50efe60083be8b032ff41de44178d0a105c2c08bfb0b6a302a2c0c58118311a165f2868197a219fe5dd867d974a160e5cb857b970215d65b6840187b62d621fccaff06150f6e2bb857508020fe458f8afd07b515d62ba8b4a8aef2b9c214cabf15a5070652981c087a729440e0436b88520dac1e98dbe86d70dac6e34429885215dc1e98dbc8aef0dac6e244dd89ba36142bd8d7c89bb13746c645198a32360c2bd8d7a8a3313746c54427884e15f4690442789aa34b2212c4250afa347a212c4d51a55106620c857d1a35106626a8d268823104420c8385189d10662bf8c5c8823317c6344409881210441c28c4c882315fc62d440998be319a1fec3fd08120e1462544098afe31621fecc5f18c90fee1fd83fd070a31221fec57f18ad0fee62f8c6286df0dbc1fd85b518250fee2c08c2087c7109c1f185b518210f8e2c08c1e877f10941df85b5181d0efe2c08c1c877b10641de85b518190ef62c08c1a876b0ed4208834916460ff21dac575169d0c2e185840907f60f8c590430b8aea2d320e0c3bf038215dc1de830b076a160a1bbc37712be20544ae436586ca255c401895a8a17141404885010a15051628c895480ab0bb40478054824b0bbc0c081450249172e36886a480eb0bb4056808f00e915764a8888f0aba172a29dc24b025a) (q (ReplayFast.packedGroup 6 0x6c01a863f076105764a8812b0526193c100821a82af1c1c384895f0b0e0e2a070c7090715028e2cf80a30c5e0f9a051c0a312b61b0c10d884f043e0574050816112ba03840ab812110d9055e16388790f99028e051817902560ea432740a392b607842c985e50d5223942c285e50c7625542c986a9041a238c4ad80a301ba1ffc11d81610496024430a815712b61f3443687f7064e255a30ac2c7022204841a986150fee14a22c2c3a90c9e25742ae85d70e5907864a981810b3e0ea435386a901ba193c31d820d0252090c0e2895d02c20ec42ae82c703c2161243cc3650fee255c023831302b6192e193896a8b0b0d2c4b543b180c221b21d7c62f0d6e17921d4c09f0b3e1aa4353858711ca18ec4af8955024a254c45984a08403028c325415d8146027c32580e3852e086a06fc84f089d010e043846f08c611a4202841d081e108c1d883af0752037c100864f12b604a44a8804301c22572021c95b12a2010c35b86c3043e058443c886c80872544436812102b60574163896b00c2010c0b081c30ffe164c35440e181ba16a4106864f0252161426780e10d96203c43d40e191e216a447f820d099e1b2c0e280e301c2087a06ec62f0c762554267824901ba087a02cc059005a070a43cc15b02ba25aa412c20d055220942d440df813e192c10e821b02c202a406f815702ba256c436c7cd06ca1fdc4ab831310da011c43c415792d6256c0ad815706960b1c3e687f712ae228602383128f632574162871f0f6122763f487df067d2266162846b0e0e19e2325c95b1132257209dc1390276254c42c895484032574095864f12b61af4325862f05220802325c12b113a053447f88f1103e203c4af85870292051c335847f12aa254c32585030b4a1ab244ec2910435226604f814d11fe18bc35e88f1101e257c2c38149028e11fc4aa89530a0611e438f4897808e0c3a43dc953041a257c2c38833038a0e2c01e887982220b1a43bc70109dd21ce154836c90db255c18a89850631166e0bc886d12ba23fc2cd887311e121d6365847890e705e435e895a8b37193c0a682ef11c2207c407895f0b0e20fc0a3859b12aa254c4ad850308f20b1235ec919122a1af2436c127013e0b1c4ae895b0222048c47f830910cf203c48a88f090cb203c429485f8742256a42cc6cb0d891af64af883f12a918d64a885e50d56254c10681cf0c6a027c0e2463f8d6e1af431f413d827a05e43274857810a0d0a42ac0f900d603d2429c91511e11cf639e81e904aa0b220f5c961107a13ca0f1cb7d16fe078c0f582c687a70f4c34e833b171a2e2c3e5858290a31f9c3e8484f843602f410f4105820a041c4b5484d92a2156c44785c486bf0d7c3eb470d8e1a0b944ab484b82120fe23ffc20d0d96090a3bbc441067d1c163ff87cc87331fa41b287d6814f257c1c58395014e0e621a4c5c716d6254c4a88b570f1e0d245b98b8687a7171c1e945ff8bfe1c1220cc7770bfe106226ac5ff09a91a762e3869c8aff1dec2bf43fd8ef60ff22b5c5c7038215ac5f644098ef6102236fc77b0dbd0ed62e383b4908f171c1a443db8382171c1ed433b8b8e0cea1fdc1c10ef6171c1fd8cd6870b171c3bd81c1070919fe2e381c10cfd128e2e381c10945105e0e0877b0b8e105a1dec1c10b8e1dec1de8cae8af707042e3857a8aeb171c0e085748d4707042e3856b17cd11c62e381c108e110062e381c108010fe62e381c107f10bf62e381c105f911ce2e381c108e62f0a34dc00b0d4517062e0869a89bb170426e45198b8214622bec5c10af91c463bb87108e1f1ddc38744258bfe1092213c5ff1a12109a422c7771a69210e3bb8d369083040c01a80d6907f0524327483d8ebe256a41dc95f031f052c121418d831a063c161483989d22f6a41bc0d512fe034a419c3df028e0db2418c11d058d20be4a885cd13ca150a416c1bf1356071a415cbcd04c22f3a414c8b312bd209e4b0863b123217ea412c63b12a914fe57d853f15f113fe31d84ff0d9a27c4352481d9aca359c2888d4d1aa120566ae87bb1abd202e6ae8d5f101321a4437845c900f07042e3840109d611c42658b6a900b205c2f948038fbe1f3a111c081049a088a3fecc81194a1fd66448c6b18e518665be878f0c3225423f8cca118d61a2a3f7c4a70b9e13243f547ed8cca27e42cd43a790c60e9c4af47db87ca0fcc350c88d1109002e2e386a10fda2da43d487db00151fb61da800a8f531e3c5aa47779a5e0df469845c7963604bc58e45c18b8e255c2e0895f1b021ddc3d447eb9b6e0daa3edc34906751f661ee83cc816f02dc1448033019d1f2e2658b568f870f741c547bd990232223ddc87310e20b223dac35b06ba25aa3d9c917104623c2084cafb02122be23d8c6ef0a39188631089548c63013431847af902e23c2318c033005d09ae4ae82c90c621bd4135873c808300c4020802e8f5b0f7c1e647ab911a25723d4c8bb12a5128644884a08f43254444f855b093d1e7e17082cc8f37118416486f50e791cee39d873c8dff0c84163455592a2180c2aa839b13a6173232ac603059107ee30086ff0caa07ec164479996fa077c5bf430b979a1a0c5e7430589962dac2bc42fd860a0bf41854797806e12e406743d396d60ed44a98b8b171a1e3c5b98b55069107061e9803703811e566398c888f272df430b8b7e8f23) (ReplayFast.packedGroup 6 0x322469d810d1956128c342857f0d1632846598ccb0de617fc38782d7077a1a3c5db8c970ae60a1c141872f093d03f607e87fb12b503f607e826d04d2215207ec071007603dc13980fc86b30d644ad85bd12b10b5e69d8cc719c233cc681885e83271f8c4ac4135826a064a07fc1a9093d01ae07d898501fd00ee033806d043d00e63e7841f0816167c45186bf0102100c03587e90a5a02bc3618591006e21e41498021003222b419680390fbe00ec19e82d705a122b63ef895885a3130416847eb9a76257434f8d6709ba129c3f584c90b9e14646b08d630a22353434c48ab99de229e4228cff09a9228e01080190d521a9c10689fd028a226e046895490f3107c039859f0102100c4cf81a910f2255443d85910fd21f3a43dc6bf10c521e601080190a2e020410f4293812e0a4a42fc4251086350c40e884509aa217c67f48778efe1a923b2c0210032255428b808d0ec921b64348d5e8a132df42848b7e89a701442694099812e027410f407180e2026410f4835804200644aa82a30289195630386548e1b1c3427e477f8c7218dc1624293813a01bc149406b813201ac149c21f05261dfa064cad10132032410f46358042007c00c85170c690d66673835919d1043657d810d15f120764ae8d3b1a7e355c38c85c1094e1fac26485cf103a15f2110c7cd0fee256a039c403083e008400c80730a2e1432039c83512a2167c4aa87cd06ca107c201856110da01c4039822110ca09b413480fb0ff6256a436c41f12aa1f341b284030ac2086c10e809910ca09b413480fb0ff6256a30fc9090c3d219614988638d5227f4353485f99de334466d48538b46255a194cc95137e325a192c325065225aa34bc6970831212e2c986cb0d5920d6040841f08060a4410d477f8d521a9c10689fd04811c8602880f68e1b01444a943b992a606141dc470992aa140434386bd8cd227a4333466382420b1a32ec955176e16fc320cbc117ad18fe568884a8c6b113c3bf45178496145a30ac24d12a90e2e1c5811707250fd61fa895488ff2554281864108fd175628184808b772f345e785bb0d1225b22d6c4a50d4916565ee85ad176e2f02292c7df0f9d110e4af880f0886197227bc7fb0f99133e1b287cc8963165425882fe899b0c2c3c082c887470e8c4b544ad8b2a12b223cc27f17c50e0e386838288d71f7c390441d80b6017c06643e7815a02bc16143e19086350a17bc2f708b90ee61f2836c87571aec44d861e87531f7c39082e6874b021c29242eb82921e32174c3a510c6257a07ac0f5132a03da173c7e90fbe0d0a172c12f0bf10b563fb860085a718ec159c91911e108064ac834713160d02016c02d080a10841008087100605741a142019006256206ec18302d203720f0c587028e11e44a941d980a213320aec7e90f9d056e4af866313d61982016c02d12b21f7c3e7415792ae254c02483e50626018425e413b808e1362070c7bb00060b1a06ec6b70ea61a9a016c02d07720eec043846f08c611a4202841d081e108c21080e101ba0804327813b075e254c3e683e512ae1fdc4ad413b8256254206ec0dd003a006c1f0814d013e086c10e8293024a254c2f288e50c7625543e68149044e028c4a8859312b61aa41d5844f027613f206ec64f025625440ab80dd0b52083426786cb12a607640f04157825625444ae889f002e04944a9859302ba04944a9895d025e00741ea83dd12be256c40784990f9a0d943fb804702ae087c0b0896b02b6056418b833f05ce130417482d305a105764ab83a112b50386070815d05660ebc4a8820107510ace4a983e512ae0e844ad415d87ce0b1c4ad811102420d441a587cd06ca1fdc18b895700a20f544a9896b0bca057414985a9043e1b2c124895484571c1c33c41e1808a20b20abc2130526137a09dc04712ad04961f2885f12ad045647f88f081c318bc31d83e712aa0b1c4ad835106960e844ab83d512d60374124809f0439010e08a828d019900b6021808708de118c2348405083a103c2118421005a0f140f089510276005c4ad80e112a218bc4ad813b024a25441d7412592ba23fc2d4886510f50386092809f025e25741d087cf0f9a1fa414787df0fca0ec444f833f023a1304163844f05a20b5417580e10b3a12cc3a885c90b8a1ce411586c30566164422e805911e6175428e88e50b5103864ad8957008e000c1b2895102ae038425285a9041a0db42c985130b22016c18882e505cd055e4ad8951113e166c25285a9041a13f41b680910b261b242898591006e17241e08603093a1852092c95b0276193c10e821b0d7a0a4c0ab863b12aa049411389530b260e843e787cd0d52255c3f487df067e0474163844f08d5055e0a6895b074216a435385e50f9e255c106887b0b3a254c3f487df00a217840ab833f12aa140c08e8667058e1a1c341800309ee21dc164461589ee13ba2cdc81f0e91038638380e089bf1ffc356863b047f25541218991047d11ae02384fc82af0bbc162814d0b0e055c4af84df08d6214c33c883512b916164a981c31306071209dc3e70c5e04ec094864e87cf04a432780a90439078609580a30402193a051c12b0522086a016c0a312a20f9c317895102f2256c2cd81e100590f9e095829104350ec63f387ce875304ac327402d803625440bc83a10d56179431a83b112ae083401684bc83c3)))) (q (q (ReplayFast.packedGroup 6 0x1bb226bccab09ad0f6e55e83da87f732ac55e88390e5e0fea33fcabd107219fa251cabd1072128a20bccab10722af439784168af72af42bd4575957a20e42ba46a3957a20e43514471957a20e42384401957a100217ecabd05f913ae41c84ea88e720e455e84728d3720e434d400b9072002c5d08bb4894f24c425344c9926213224b2ccab1965258e41c8b9e929f20e45ce494d995632d24a5c331110d1dd601f802e877b19cc3ba4385907232ac55e83850d1e0ca41de47ef926213743f7494989d22eda3ddc3a705e21eea4a3cbd9174619f247dc94311f52516447859f10fd250e47e808712b1250641c8abd0af613ac3d48470927f09644b546818d020efa49ec11f067924ee449887e89cb258447f84e49273223440b887e926f048c06d82c6926b1b34311874680bf026c02f86629267205c35049138df2244a194cc7f06523202498c95b1262257c6cf89231b4124c66cf83ef1b4116565e3859483b307644ab492f84c2097416345af8b5e05d44a94839972607dc5ca463d92aa2ee45e2883883ef18f40fb8954868f354467783468eab0f846aa45d18b5617420bec17d0ea924b6345892b8d0a15fa494c05d0199249e151817b051202c42378280924b2af45728109080118fe33c82c4848b145c12243f9957a0fe431f491b975a2f0447b462b89aa323229fc62b0c5a0b121fcc3f905fa14fc572491392b21f7c27349078d7e1aa2481c10301a124061df8bd717d51b7606382c6868f229c69f4097867e025c1a344578e5e115c2e3877b038215dc68043bf8e5e0efa2bfc72f0afd0f8e39783e288ef1cbc36e436f8e5e0dba1c2c72f07090ef639783bc887b152c2f94239887210f40e84235887a11da068c03501a1019611c823506d9018e0318065047509be40d826e8f072f6c2ca85bf0f0523ee2a588ff04350e9e17483a7058d186e5be861b16fd23de2748bd681c30e9c070465f92be197c504866c91eb188c42c46ff829a11fa0a7cc95192e053c37f48ef91fa219a476c5cd11d7274c31346098d6a1b044b646058c0a182422e48e9800a0b22070c2e901c1239e4af87c307ba02cc1ca4293852618d604086348f871f0c4af4835811a20d2471c7f70fa9093e127824912d52366046806a91af0a5c35648d592aa092c0a1823e91a7255c18c89850629234619689591005233e44588a9110d149e64a8527192d23364ab83eb1197014418748c98ada15223d9c6290f65231e4af83eb08f923161268081032519de33b86668e5f2fe414b8bf686771cbc19d83f316e50cee19d8b8a87e72df45bf8b6b135e2da21f6c3f307da255c458895e8ed317e4504851c86431da41908956918707c41ba883e918316ac35248bf810e0a4410d88b79362086245ac741102e2572456c7df0fd20b9c08e833e85bb0b74166447d92be114423e4879901a22cc44688868ed7258421d876a8c6305f4318485f87ce0cca0e8c1d1039a25aa184c013001e257c395845102920c22042c2c70a2e0214055c071013200ec0554845910a27cc43e484396ae160c4a88b8717121e3c5b48578907733bc67885bd19a61a42419c9510c06155c31343838706256a416c36706d92096043821a900b358428c47fd8ff61f323f6cbcd04ba2f3a223c44708ed1b6e36686a48dab1b6c36a8bcd179e2f145dc89b7176d1f8e4ae88ff0a391d7e14281fd05011c4628e82b90c651c3e4b084bb13fe17ca2ffc5ff0e21109e213871087fb109c38743bf877e0ff21dac3b517151cbe19d8b8c8e23210c388472190863512208c45719d63402204c4090ef6104463e4507881231e226ac40918ed115e26a8844884b341421243f387da257c45983f312a50fbe4ad892508ae25521f6c3ed12ae23141f7415782ae141a06ac10307ce03520f5c45103d504f61538824824f049c09e471d9232255448a875f10751b9e40289608c6302bc31846c3830220ca2c5c16d0e3912b64af84510b150cce0068332850f0c0414343a3896612b21cecd5d1abe0e741d14599905a254a2a7c62b0a9e16642a446198c322dfa2c1c69d0b0517a63f689548b6b24542f94573854e1c8229bc91909e514b61b983750585139631784ba8897246448a844a88f32584295842c8897112c4af441f8a560b32205c70b12bd100e365863b0ecd0f4e272895a85af24544af428786e61e7a13acd03084909ce40b88fd0be509be2a9854884db208c4b042698e020754164419383fa03fe142821e81fb18a415940fb8a8a1532064c5ff0e1d00e601c87ce80e7100423884eb0f1e2da201cc41f080601cc01c8951133e01c409587e901021f9c066803308761f7c4ac403980721f343fb895a807300e420f84030f9a0d9407e87cf01021f341b28c8112ae257401c846f111e35b455e810d00e620ac2f4841f17262e8c34d8cab0816367c67d84211b22100c06487cd0ff6256a064cae5009a014417e895316d21a741e984cb16e62e7c5c38baf173a1b6c5d58bc70b2a1b7407d8081025e2b44064828501621fa429c853701fe036207dc57b09d616dc5eb80fb0fd204ac4cf81a90876064c2c840fb97e22d541f184a308121a042da83bf07fa31e464686e10ffa32d4373826908f209d41378071007603ea134c4cb06b204bc63585e910562e8c5c982fd0d3a2dcc5c38b9d175615e427585b717ae2fac1df83fd18e6) (ReplayFast.packedGroup 6 0x1c744ad4a1f8d7e1a9a3a7c3830e9e0c3a2f5c20d0bd52876057802e9437101c4ad49f9827e27e250cc4d70de1259e0fb8966942f145c191824e942b05cc509c7290391192e31882c2846f2f345e782370e5e0964191864a94231adc2ad86268f6f24143db89128bc30aa42f04a0b8fee0c3a45bc297116d181e30385c88b9b18242e6456d85be0b1a2a7c56d0a9d02ae28b80ab058d208635f86a68933257444f855110421262504c2a912a914de4b0863b0a6d12164ec82c3009e12120ebc1d7058d260e453898319dd22de45b80e284e709cc4b0428d92d6093c146821e940f031410c48d7841a235a502c02d0bc5280e0c286ac94030aa424249ff8ff61f324ecc18913b117ae0a685eb06d9097e35b80e284b7097c12d82c68b1707fc2c54305860a1ea44cc49fd828227e60eb859893e7199433389fd12a921b64368d5c8e23039c18746db8efe1b6a055c0810155131e38884c693df07fc10185e293db2554228814b0475063e4aa8451031d27ae35b853f0d4d19065d5864112f10c162c18999060a204a4ebc1bd13ad27a62c483e6938711bc05889c293cf03cc08d831a91b3040446c49e381e6046c18849e181e6046c46949dd81ce0b0a06fc0df01f127660c082c293870614153875e92972234406894a937f2f5c1f1499b85fa0fe4572899b15a11ee626a89dc8e871d0c4aa477d81320b1a3bacad112491dbe65186ec8e7b1a8c33f85bf12551b5e4ab8c7f0b4625c2266c78110560d1a178c14f05e2149a004c7f9123e1b5c00443ff899a000c397436b87fe0daa105c20b0ce51abe35c86ae8acb255436586230ac9085e10b873d09cd109667784248ce702c44e142998a0e32320d7c035035d08264df852680eb082403a4235853208d22b2c9550aca19cc3b744fb8f7213ea268c5a50ef910564ec84d082f305e43ba43f787ee1052357c6230d961aba3b7c4d113b21dba32ec65d12f110b64e2842c93870a240b789c293bf0bf42bc49dd991a276e65189269363334434849758882021c10f465f92be2484385865e92c72e8c5d585b71361253e6708cf28f7b1ef44c941e796fa079c5bf46a39746128c49589490d45114e10484528ebb247c3ae493f811a03d2229c9550552114a214cbcd179e08dc49f434788522df20bbc3471ac104ae0bb812a81c335740708d5e929b24643d7485f8e42207223bc013002a217a204c47708110dbe1b784088dbf11dc36f44a786de1b7a1ffc4a707fd0fde25383f68ddb25343764947929a332a493c94d19910ed61da896286770cec4b143e397e20f8a409cb89129d10be21789608d87167c4ba412b83e204aa301c60312a118961028926880f1fdc4ab836500a20c4a1bac37d080d09be312826e824f0dd409346378d86254a270c637102615b42704131825e04c248dc91b128d24de04e8936885f110421d842e8d0b00d408181cf008a01a22bfc6850afd274e2d589d287eb255431c85030d960fd209dc1030275130e22088be895f130c257407b80f601d2166c2db0599275e22780f893ab0a5c14486a680ab01fc02a4079811601e20b8c17102da0b0a351c6a30afd247636586230d61090e11d806d04851b4e48e86d293a71b2c31186a493772f5c340491b9376246a2b5ccd119b50efe2b583be93a3257444686f90a39273e3fb87cc939b13ac2db46858cfe13a434249cb8fbe1f5a1a4c349129d210e421894e92cb32844b2499b8d9a266a4ddc9bb17ad27264a98b6b0f1e0e124e1c2a70501270613886a4937f0bcc0a749bb8b7e2ee24dac9b50afd23de47b895493731b3435249b78e4235524dac92d0d0926ce5ab895112a62dac3c789909363251c2748bd684ff09fc35249af80660b0a4d2c7df0f9d268e12e816a934300d40da499f97de0f8a4cecd5d074e357a4cdc6230d721aaa331c0610cc526665c3894e932f2204505887c932b093c10f412b825620fa214c42916fd264e64f8964932315e4275498f83fe080c161473586ca1f5a2c7c0370e6908f64d8823c8ab3159c43085590ce6163a4c6c21d133e087a4c5c1fd17c526262758bac925b13ac33e468f925a1a3a4c2cc751911260e66d8981993e259466247eb8fd625924bfc72f000a1332306cb7d16fe078c178860c928f2eb44a348c183ee07d40fe89550d9623024bec3bf175a2fac4a3cbb70cba2f044a3497b99b622aa4bccbeb077d19362758bad178101e603c864c8d43203435045758aea15fa25ac4b50e6d25de40688b10d411eee6ae87bb1abd180e30185570b9117be05882850bdd25d60fb81fd0d491636368858d13f61aa24b9cc6b070925c6345868e8da71b4c004484b8c76212a4b7c59f0c5e1a9a4b4c08d058d259e0fe86a68a9315a42a4459792a2165c44788329263167c35348c3901a1cb23f8c1f7040a1a9a2d3cb690fe2254a137c5a70ad209ba3f8c57b0fe11f5638983e10fa91fbe28c87ee9073026c1634805911a221a3f8c4eb0f9601ca3f5cc8118ea32243f847d59aaa34fc3bdcd651aa220143f7460d8c1a184416447758256230a397cbcd125e2f3a2e7c2f10591171e01887748993173c26445778ff61f52039c839157a01ca22bc9310fd510666558839157a115a0e0ccab157a20e439784190ef607042e3857719f92076498881c900f20e455e88068d1f32ac347456b957a20e42b546ed9956)) (q (ReplayFast.packedGroup 6 0xbda26fc51d07ce108c210895500f6022c4a8840f08de137c1d784230842255403d808701162544202840f08de137c2c984fd099e00fa2a4c95707410b8e04382e28a3b103c211802d013e027411f44fd91460a5c04c44df92aa254c518876513b20b0c2f185c7058d0ce604388030842101419c833f0fd21f3a26dc9190c760fb41f283dd12a6257c2c9856f09b6154a19cc46f08fe256c124806101162544260811d0672113c31d85a9041a1b2c4a9805113d2238a23fc8030842021c20283430fd21f3a19cc63b07ca0f744a9895f0b26154c2a48875030e226217bc7f70f31056e3f387ce807f113c045895108de00b416382c3006200fc06b84d9052e056a171c593014a02f426f82970d6e087a15cc0a50172166212cc95700a203d2124c9ff12b508064ff895a828b0064037814482c318ec4aa8421081e108c03d82c3005a027c126823e82b7212c4aa40619006022c207846f138e11fc46f806102b613044a8895d113e18cc07480e710b605842c9895307ca254c028886912b505864ae88f311f2254435386b50f9a11744ad415b92ae0e844ad406188fe237c045895108de16a44e38015002e14742f184210f3e256c16682e308fe237c46d808b12a21014211846f08c611a403088df11b6056c36486cb057225542f283af052e021c36089750a5e0cfc12487e906b625ac17b87d280c3167c10081610fd2256c19c835b00c21a9a0b0c087067d01864a9805107ca083414b86b7109e026410f87d3058e113c0b084fd080e0244193806112d60a342cc8259146d147628e89568aa721d436585ac8a3b1084202851d010e0cfa23fc08b12a211fc210840509a10b5e00b80150bc60b5a28ec7e9092a256a16bc79f05ae256a268c087067e1fa43e7447f8982147444f895c88ef0a5c10f444b92a60b1c39480a90b090c764f0820102420444469424f863a093a068c08701460c5a045c44b0846101404583b10522021c427897508421f3c1d488ad013a0342225c959100506be0d782c685cb0a44412408b8116256a0f0c9530e520b1c0a0858482fb156c3f1408b8116255c1d040ed83961ca42278097810620da045c46f01da1084211809712a6256c4018959011605f4076807d0106154a0bec95d029a18bc47f833712be05f448c844b12aa052418b417d91e2207c0be862f066e257c0a685870292078423f847682fb0c5c17680750d721342045c80312b2271c237808b012e254c4ad84c10c5e03b4210840f0846192c0be83170c9e257447f83370f1a179435d86b30f9a202444682e48d7321d44aa40d1889e03b401682c707ce0342325c62f05da01f4225807512aa21d423b895c8aa700b418b40978f9a18bc4ad8097066e257218bc5e30c95025e4ad83650ff6014407689c7012e238446e862f0f5e257204bc31707ce00b44ae88ff01fa025a18bc62f0f16255415988ff12b9025e4aa82a9127d022e3e785530f9e0c5c4ab80970115154e3ef8958812f1fa421084050fbe0cfc04b807d1409022e18b89570f9e1fa40768421080a1f7c19f809700fa00b43254077811601da23bc8ff0e3e23c2225c43f08ed0c5e18b87df092a256a18bc95b084210142a940ed884210144e38803062e03b4225895b0aa7256424a87e9010e0cfa225c62f002e00544ab85e30f3e256c4af895d066f23fc43340ed88de0c5c4018959084210142078423138e039c074895d01da200c043895881db282c2a9895711fe18bc4ac8897066e027404d806f12b6219c3e6895f06ca1c341ee82970d720c3c06980ed08961eba44bc2e70f9d154e4ae88ff059e03a4073862f12ae133c4ad886712be239c1ee8897058d134631782c50e3e154c26848cb92ae133c4654a0b92b60e8248bc0370b2121a62678a0b0f990c5e4018959010e0c5a221c3a112b50c5e4018421080a108c2318469147e26344ac80e701d20b3c4ae83170742256a18bc95710d228ec16384cf0006011c187831707da0f941ea83dd12a6285c4af895512b6245c2b7863b0e12110a51fc33f0fd21f3a51ec95302e60f942784a3b813a0b9c3e74a39852200d42c84a37829a199a434c291109d216e42d886912be0f741ca4a358522145c055812d0a1928ce3ef87ce9447288c4b04a3192a60f9402885e08e1b1aac2f2870c941f283c43f43058d3a254c5b58b730609246e5d5863d178e1e0a033c06700de0d021dfc3f90d3a2dcc4cc8bad08e6246c1df455592a2164c2aa4a2f8c5a12024dec88f10fd23ae57281090af51b5e63586d68f33255c18889bd062d17364a884ab0b26078c30488ea83c725442c984ab0b99075e5be8b7f03c6254426589530f32075a4b1c0a5017216124a4c63b0bf5238e028813d099e03e23f0c961122a17ea278c1cf009213c230fc95b0fce238a275cad115ca042435144a39a82115a107c7e10c3d001e1078215000d0efe1fc869d16e626642bc84eb12c62e8c25183bf12921a02516c8cf08b928ae0fb81fd0b5128a60c685ee905f12dc4174a2785be0c423c5c95f00a20f940a584d902760aa425684510716040407a878b058d288e22884888f17023c4ec80b2885310a418e823683b303e4065844e80d7113c163808b00d501e603c82c28197288c0ec40b3819602cc0e44079931e0f9c03c439b87361e2c23d4a258626288e087830e81bf263c1f380de9443) (q (ReplayFast.packedGroup 6 0x210a12dc3a106690916122895484b32584124c537141a209a03ec41f058501d603e80748457257c395820185be231a0e0c59f0a3d06c62b58cf482c3152c22085fc82b722342a641159332132c421410f96d2254c4a88b5509962642082c59f12a103f615c8219018e02a42cc40cb850a11040fe8824818707f4220884e811706f423d81b1058d02063df87c712d901364af845105d500c6377822a805b203c4ae4013880a108c018862f0c762554009800f002e00b40b080c2802711bc018863b12aa18bc06589570116254400989530b261084202840f0846271c03d85e3009a0f9c1498001094a020406f83b1096604143ab82970d52257444f84a88187157c31a404d88de108c20784050116254400989530b2600c4317863b12aa0a4c06589570842133c3e7846b115a080409d80de8063032c4ab846f0116254400989530b261084202840f0846118c23489c70b96256c08a803105da061c2d683af0a261b2c4aa80fd005a178c02680cb08de022c009895112a6164c2e5811500620ebc0c385ad0d9625544ab82ed0846103c20280fd005a178c02384cf02760f9c0a2815912bd013606f815b07ce0b0c026810f009a0eec1ea8a1d099e136408380c31329043e0118957099e21a408782b282b7255c16689e1059e0f744ae895911de257a0acc8b3104612820a2c95707ba0496170830e822b11bc04589510026254c2c98a1f0196255c2108405081e108c4e382cb01ba21d4289895501fa01ec01682c30bc6020406f810592ae011c40184cf12b20574043841d067e039c3cc4081859a0b3c40189588063256c237808b12a2004c4a98593143e101420784230062006400f80210202020408288f50c2a056a082c0fd10961b2c48c82f7052e09fc09780ab01ae087c01b82610cd60c3425085d307e100c6237808b002625444a9803112aa1b2c2d440fd8042007c00c89550c6a02ac46b814481f30fec34b81c1007f16f465e403192b611bc04589510026254c2c98a1f0b961084202842300f6257438f80f9010e00fc09785510ab60874162824b006103e64ae871f12b223f4478849912260b143d1859a81bf255428b82c70a1a029411f40cb8742256a037c3bf12f1004e00989591005018601b806880271f341b2846f01162544030813d00de0054009800d0842101403e83e700ea25544ad863b09fe1fdc2d489570d960f9402880cb08b2022c4a8846f09fe108420283c50b420c7443280de8197275c45687ce80df022c4a88421080a032c01680830f9a04f41b2895b09ee1fdc4ab805101ea01bc17387ce8197021c06580f908de022c4a8863b0d9616a207cc95b08de13dc202842101f2255c1f2808b12a2032c40185e3063a0144207842308c611a44e38955055203f422788e30f9a0ebc26788cb07ce1d3c20380f501ce1d9404882d706820cfc16384ef02b20c9c1ab828c81fb2554154851a81f30e844ad40cb900611bc202842101160454065803f11ca25744a88125101e257c09e83df01f20f144ec80fd0f9a1fdc4ad40fd92ae0b8446540f98f9a03e43fb895a81f30f7c4ab85e311960c7417080f88197021c045895112ba11bc2118405025e156c06a89e50f9a1084065800101fa0f144d585a10d4e129426887510966130407387390e8a232a07ec7cd12ba1014097808b12a2156c211821d027a04542378105024a03f43fb895a81971014097808b12a2156c211821d022a11bc4ec810513b2092406540fd92ae178c07e42498fee256a065c2c3009604944ab85e307ca032c07c813c822b0d943e64105881e108c31d89550eca045415485e307ca01441b68105044e055c38280f4822b255c22140fd92ae01440ab856104b103e61f382c30096275a06ac297010e086a01fc087007d01863ef87ce807f108c202808b12a2018412f895d011625440308421080a103c211846f007e035404e82e70f9d00fe01f895300c2101421180fd08de101421085b905a6022c4a8859d005a09242d0803f12a6118c234813d0f9a16a4519853d01f201444ab83a112b503f610e88ff022a0b6c07e895a824b1f3429e85a881f31f341b289530f9e057417388ad067e049407c847b037a0f9c33180e9143504161b287cc81f303e4081895313ae096c1eb8104849318ec2528955000214940ae824885a7022c4a8889f0b8a12cc16988df0c8a190c3d842d388de1a9a06ac21d11fe0b4c08a403f8b720184045895108421014211846f0b260b8c17b895500ea09344ae889f007e25441d7403f81c6092c249849f096600c425286a6806300b404589510842101400086ef0b3600c41618383058e22b439a87d70e761cfc1908957009a1e62018c01d005a00041f382c3007e00c41cc80d485ef23d4071884a85c711bc045895100c2108c202821d075d0b6e4aa82a914410b4e0ad895312b60b4c504871c8493092c12441158c5e0452159c8d30626011c02682c705b60b0a124c07506860cfc161811d058e00c406a4241855223620adc6b71096226c35b862f10961b141068240817b255c1ef840a80c301840458951080a103c211846f12b6056c05280bd017208fc4ae863b056623fc17189530742255c26d805112c606fc4ec85a1041a01fc23b86ac82b7256c2a4847f02b6256c12480610842108c19c895500f61474161804d09be1f3426781210222) (ReplayFast.packedGroup 6 0x201e1da8ba300162ebc36a4805976e255400586d90daa16fc5d18bae86bb0d744a8406380c600ac16147ef8fce1f3a3f1c6b712dd1e0647689508eb31c94069463186ce0fb44a981bf135218c2169c953041a053416945798e621f5a0fdc57912ad07760ee81fa8e6f021c22080a383fe028a172c2e5052204b4163844f0eb1143622d845d0fad085606d850c83f307e410a86688dbb1ce439b84c11139196e349883a8c9f083415085a8870302c415188d8852702c409d413992a60fac0a5873f055201441494129825204e41c0864e8c031e044b045058a0a1fec30044f1997a1a4c27846118c461acc36e41dd83ba196a174cd5d1abe21c41748b7d16fe107c2af87bb12a218443f0c78f12a5085e11282168fb3254c0e881730b091f4e22084378862004c1b884368d1711bc51443e993262594194868a873f021c427436386c60fa41cf47bf92561ede20f861b12fd1cfe4a9805107d61cfa3d8c95f05c2231a3d6c18702d216ac2d347a38b3e21ea1aec35d0b911e8602884bc8a6305cc011801f00360f7c0f0452f852214c212bc0870a5d02ee4a8818302d2227c259825680ab02ec02a479f914a222c44346838d0609444aa43b992a601441dc478b85260db23c0c3710d711dee3708c6b09a90bde6a5871305ed1da6096859c8ecb0c7c1274759806a03623a9c95316d2132c39647519236267a218c431138e12223a7c03308751d1600c80210109043e087867c80db01b44a9470b8b5612b6459888688fb16ac43c42f385e60c4a08bc95312be12b423e8117007902060408ce685ab256c38582d481d703ac074889c8b170dec2c546e3839604b44d146e18dc21b8c1948c8c8af301441f2830e88c30fe42bc430b8fce0c2c3c0846089b70fb445988bb0716255c39484da869b2564041834d06b60d1221ec43d118112d63fb8850887b0d2421e89b305fa0fe45728ad10e8a256a230c461096a1e6a3a2c7fb10a11cfe4a9814b10e5172e2d585ca8e6b23dc4bc472d96e6266238fc99f03fa2f8a38ec37d10fe221c1b88828887b07f40fa8be312f9087e043821f12ea10f237ec80f0fc11746365875882371b3c338405f80be113c08d833c878304bc0d483c0874b02241d242a59046174214ec29d054a25aa375c76912b907b60f6860b12a118fe37e86eb0c7d1c6e45d89968e1b2f145ed470592c2081435c46ef96fa2dfc307861312d91b7636386b08abf186c2af4661911a221a1d7c66112bd01b609f81cb038d00f64aa814b007a063c4f6806d075d1b4e41a89548ca3255c17088cc897312e44a841dd83ba1942337c5050ff608ca1dec2c9077a140433746618ace257c430880d0cc11b164a980510d7b254c0a383eb06d91ae64b0845108550b3616782cc8d03074c30b89508c9700c4162434f99ce0d3c674457386fa0eb449d403b807601c42b9464592ae32040a786e48c87223416b46358cfe13a4340451d8a3a2582318c3ed105902060408ce88c2b1fdc3e645e59122161a176c953039e0bb225cc4b90b8917864b088230841173e4a886b70f41170e13a88a7084e217a2dac3030fb112662ad825686bb27c42e142f79aaa0bda025c9530312012c24c433986ba0ce22d6c021012d169e3658876838f254c0e28987038d16760fa850c8b0f167c16b45618b3e26e22afc7930b9e075a2a9c5450e5915261de84148a3b205c28e453d8bce000c18943af875e0504163452587de246421545139176144a28fc0870185147647f84ba8a27151440244ff816e10ea0bec89f02f9124e6a588491a9908f62d783ed13ee124a11dc23d047505f60be895c89fb229c278c9b119e11396043821b11f611042f944df8b3a1d42216c961085a10c212bc9510ea61712085c2570215136e1548051039107ae22881ea812f113c04b82c689a305cc3d6410f87f2043a111c1ef050a088a039c80700e62542254c5e50d4e1aac4a9820d00a20db42d0817512a10fbe1f7895f1246256a242c4e90f0225521dac3b516fa0cec4238b5716aa26b45bf419192a216840c842b38566255a0f5c1eb12c111c62428952877f11c41df44a192be25540a1823f01b61e32037c47100dd12665008952892713c44a94031902200c206ac6b701a911fe2f0895288f727e44a9423586ba08d223bc8bd0da511ae489895888670dec103883e88572584219842a888f1af44aa4075865e01d203bc0ad00ed10564aa84150cd511163db895888870d943a7407b83e601ea211c3030c610c4e1898ce6822b045412f44218b6a258220fc01d0032075a207c023003e075a205c037019d10162a588ff1286028a1f8c81702b50f5e40b84e4835b06b44a843d5901e16d21e2c94912c10eee2cf89ea85e70bcc2f3439987322562087c5a7021d07ae41e81eb141a17ea1d7c1c5007a1b721ccc44103ea2564043833f0686213c08e80aa872b35846c787ee86d3257c1ca89a707210ce61e88446866b257440b81608643016449442f792ba34ec17b431399d20d641b442f79a7e0bda182c6550b910bde4af8d4b0a221dea176c04908f50bae4a982a704c50b9e080871a85bb0b3c16e42c192b211141aa885682170a7c08582c0840308044af403d838a00f41b642e38d5227ec35242d7941e2202169c5eb052726a40df42498492258213fc1f70c7618bc298895484c3205c4a2425f860a))))) (q (q (q (ReplayFast.packedGroup 6 0x257c1f5895112aa01444ad86b70b3e188c485855b0f02227c1d5818b0bd2257c1f5895112aa01444ad86b70b3e188c485889f0ab607943c083ab041a1b1c36789fd06da25444aa89350bd201444af820d0c6e1adc2ad859f0f0227f4401895912b6138c1b8884d006e06241f58623121623ec24383c90796185c476821086db12f41cd85eb0c3a142c327862083171ab40c582a710ee0db43f987dd0fad022635b859f0c46242c40e89310baa057404482850f2d18864b6845d0fba1f5a30bc3650fee07622f4c95b12ae215a1b6c95512a212f41b686210c3a185c0a6850b082a17a448f86708c9f25544888676831301440c483031439114e4af804b08a518864a884b70ee1114e518807504f90846043859104221daa115c9110c41081e0848ae50e7a270c5f1416d80a22554154895f02da25540a5845282db08ac4aa895f04fa052c22883eb02da081c4a3427d92be1cac3d882c2822f2554327893104fa045a105c46f0415252e3fd87cc91d313c46778971119706641794829801620a23dccc6b12ae31fc2d187b8917b2b4447547bd82122b9447587c287a3232c495423587a208d213cc7930c3609e22c6c5ab0b19143e40c850e8dc31b8445e8824841325dc10487bc917721b4429896c8a3b16ac45d899683732f3c3418bcc8343008c010814e833306640d08526834b06940dc85268717006400d814e86ef257c4b084f306ee0fbc1c544e392c218bc28e435598d631ca13cc8e903ad08e60fb8279126107464ac81d104721ca4041835506850eae3f283aa84e3050442440ed84e209e407684e290b326242c1857b16ae21645b542d392aa2484281867105a522c6458894a8e0f255431185010cea204a16ac9210a060b522a7c54f0e0d25261be88170855037606e83ba928f090c5094943939a20ca1bdc275198a109c1bd494187d23312439cb7310e504664aa8921023124fe3388414927705bc0ba82e28e4f08140588726925318bc4b048dd977223744aa492785420a060588280866f18bc19b483f907e16fc4df483f931220fa491ccbd13b5244e4c98824921702c4353481d911a151443f437b92f62072031c37b00c523ee47f894c8feb0a643fa435799ce0d5c67448c198e6230246ec98911b923de4c489cc86a70d4c0eb483d975620f2460c80f118123be0588be28c2b18544ad48ed8fd21f5a473c5ab0a2523964aa85171441237e4aa8bb909d226d23fac7f510591906274864091bb2f04419c4e9120120be5d188988cb7196c453435f8fee0d7a32ac44d089225aa164c951113e20cc32a882f05911dde0438776916f1adc45b48db8042007c00c82970d6e02aa2d8c5b110fd23661b287cc91af1fa43e748d3839e0124034480990222e8c48d44d38162134a3a4cc7310111c1e16287070e9123264a88655059212dc1ae4669858a0cc4464455592a21adc2aa458198ea16020eec95703ba256a32dc65b09e10e4666287df19790e364af838d138a0e420a3c14b028e255421d825912b5036e06d8a068ccf25544b4824485a719a422382d30ccd214e6ae886f1abd053e0a78852919b1dbc45e86ec8ea70fcc3a98b568fc32da43f048cb8abe24b2460c9db105a22f61948c88913726f44ae45778fce15da409c6690bd627ca1fcc1f7041a27021f9c3f91332204c1f984608f171e2c4a941dd8fee077244cc9cd1202201444bc4e9109521de4a98051054e06f2439c9990f520bf240ec72110391f0e49687a90cf90dce1b982e10f8521c64af83dd06d10ee64a982a7077121a609c89508933254444f849884ab091c12a873890cf1fa451c48618876217a3e2ca1112a1093e12783270a2d1f064cf877a849f093c50b454192ae178c2a082c28e0b2584237870485f30be43e287c10591217e22881f50fa51266259849890b71fdc4ad48578fee1f32425cbb7125921261ef8a14908718ec352483f92aa2ee4274883d978226fa41dc5ab0d490bf617e899910260fcc4ef47e1904e2dcc409875316ae277a3a8c58313122d5c26587e116a91a6e34d8750906f16dc34e86d5102220da1edc82707b520b66528926904b32944a346ed994a1bb2370cca3128d141e28386e0901f141c64744d589aa1b82404c4d5191d0f8e5ec83e2900b2f644bc47a1978a2f721dac3b5175d1e0e1da8bb080170ed4005433b86762eba34ec33b176116de19d800a80e701cc2db467d80e619f22c1c07317590fe61fc85828c7f0fe434e42fd85fa160a31ac63f0589045e08b8954807b00f44a943bf877e18d20c5c18b140518c62c986c90d6a1ac20c0c8b30c6104a60c081288a0b14144ad47458f42254a1eac3d512c11bf600f87448cdf1bf44b045318cde256a1d5c90b075505f60be895c86730a5419c43d787ae2582218c53112a50dbe2188960822b2f8c1fc869d06762b944048109022a203c402836f0c46267c412878300e621645ab4805901e20b224cc9510d6e12623c1cb6b12a62b94084894084bf2f8c5b583b512aa2edc402899b06de097c3c147518daa1d42416c36f105a267a41bc99f06dd1d463a8836e906b224443f47838f06267a416cbb10c791c6e2d5871a905325545dc84e90db1209e17e869c904b2ec45d6859489a30dc4268481f92aa2ee4274870c902325545db85bf0e19203e0058bb10da91e0e5d88bc50f052026572810907b5) (ReplayFast.packedGroup 6 0x136e40d85b0877b24842b786cb077913360d0860c89931f9c3e74119901a046225ec69309f908f62b5823c894708bc5db44998d061e1a13cc82b04f112465aa895118d625cc4b8840f0f260bc2145cba316aa2edc33e895512a21efc351410b839a0a2c085447392aa052c1508451048511664aa82c50efe15a420a440197462d541f98bab12a201cc200890110562e8c44c890104f3121413c44578716232a229c59f10c510ae08883108833101c51285dc85770aec22e42a392aa0a8c0f7801f00421b4c4d38666882316ac44588a911010f8e4df889707c50f862c9887a872b35941ca426b9a8209aa1ecc6550fa50f361e683d912861f2c03943db84be1c5c2888d4c87b320cc1e6cbb71782255448084cd11310efe31f875287731e0c31e439b9aca34fc6a8839584be0e521c8cae5021201ca1bdc2a70d890dde104836a85cf0b9c1f943739ada15f21b6cd650a310d562488c8082ef1eec179817686a334ec3c4434d86fa226a1a5c34b06a225aa19bc6cf0eb901b6036895c85ef007c2d642eb87b209e2173c7a90e59046e17e87a90235093e69f824e85a731fc4ab85a30dc90a6e20b8cf108310a666778410851f1a646b142718e421c52135c7211aad097e1f08714849f0f846ab423d99c233d211dccdf0df5002e00586d8846b16dc36a422580161b52108cd8f0b81082e6c784dc8413363c26442079b2217020f2cd9109b9074e6c884c883a31f3414787ce836313b433441a38c5223ea0cfc77712b1062e0b4849883031d94127416d88c608d20a6c23b12a9051e1b9895e825307fc094407380e604fe1f9858282370f6c4cc4119916616ac44140dd844a09aa044c4d70de501b64ad83ab011201b406e815b09c61fbc23e85ab06fa257c4cb85f50be222a445c87cf12760b8c3ef87dd0fd20a24058895901da052c22882e709b503b64aa8623127d037606e847d00d903764ad89ff011203b408c806d0846046c06e816d13a5046e08c82a901da0144044895f02960f7c4b0862f11fe0ddc424808d099e03d208cc0ed00a20224211895f12b6255412c837100da1b2c311829b023202c4153820b0fde062c3e78301065a240c3f482dd05ce09c404b411992aa274c03640ed92b6255c3fb87cc81bb11bc393406d81ba2dac00580890f1e33ec4ad81090552046c09f808902e60374154895b01da0cdc4b08075028e28f4036842314621d142f183170a5610ec16682c7089e020c42b87ef0f9e0f940b987df0fd2045c1e6846908c604640e8414792b6255c42b413f92b21f7c3e7411b9ada22343f78ad10c7e2dcc4cc869d0daa046c09c805112be25dc19b86a10c86161c0188c811b220fb40c08175047a2d5c198813f13fe1f3423089a506262b941b28989197a11cc66880f50b2a20fc0488065011a10243bd8a2f1772135c27a83bf0de21fd46358cdf18e633cc104837a8237255c42b411986c20d3407381fa822f068c0cf80cc81db022406e895b12be04e44ab87f70f99037608b808912b6014406e814d0362269408b895f07d6256c3f7808912aa014412c80ed02de02c415382eb10ee1af43e787e9028e025a076ccbd12b603743f78ad10c7e02243c78b6b16e6266434e881112aa188c47d8d91023604245db8be304be267c3bd84d701da2d5c23089890cba27fc572873d18d632f46b68c810fea33ec08c41b192b226920a6c9550c460eac350864300620fb445288af06620b4c3f987cc828f1fa4043844109fe22b208cccbd19021fac6628ce103621c0c2e184f112e20e2c4748cd119b503b635b893081bb046c08b805112aa188c4ad8259011205cc1f2842301da144419b803112421c1c08c85270fde062c3e787df0fd2037405882eb10ee082c04b837f06020cb416640dd95a218fc3c78b6b16e6266434e8811197a320408489550c462edc67d895b17c6097c4a580dd133e1b945728b5709ae1cf403787eb0fea0e4467081b10e0609d42ff8c6b197a3644640897109e2229c390871505ee3644218853d19a21a4434b8d411aae115a08cc17312aa156408c81d3041a1d12076c089022e108c0b9805112b6255412c895f06e21fbc0c5814d08de0ee410586730f9e051c18082dd0fd203b20a6c95b0fde2b4431f80890f1e2dac5b989990d3a20445f1899f0236320408489550c46252c57288590cba0a6412f877b11f6364408b8259176e33ec1aa88cd029a188c35b8930829b2d5c10387eb0dc2269465e8cc519c206c438182750bfe31ac65e8d4d07ca05cc640895503ca000c1c582ed039e25c4106858509e2053445384150cea205469d87d483cb257c2188c81062633446a68cdb19de229c3908d550e32128c34b869112e206643dd8d3b0fa9062e4ac89a483131b342d4411b92b6215a08bc95b12ae215a044c9510d6e156c05d859f0f0202242ef85d90aa618b43a3408992a21adc2ad859f109a256c27180bb113e046c04489510d6e046c2ad80bb12b6062c018853f0552167c48587810312200c4ac83e509c601d40288a310bc611ec4ff86170f9902262f28881103a09844a2808912be0fb431684f906fa11443f881170855062e08d81891006256422984e28313256c4ab88568237254435b855b0b3e213405d83ab12b6255431185e900a202241f28189101a24842a7879f0a061f3422c86b10fe6046c40941898bd2)) (q (ReplayFast.packedGroup 6 0xefc41b85ff1022267c2df842d1202141c67d8d3b031632f448684fb01b9062e6a687f501120324389822b047a09d43aa82930f1222ac6688cda82ef25545bf87850a9104ae40587cc822b0aac4ad800b00da254c0c5858d0fde2b4408a8b6905f632f457287e1021216ac2088be312ba34ec321851d132e0eac6a68c811172274c17187cf17720ee436485d70fba10b44cf808119a22dfc45d87350ef605dc3fa812b16ae15fc11542fb80da254c0c5815b12b9062e03689530b56062c00582e2856b261415a418b8316257217bc7f50652276a0c5c18b00da11f44a942b598d60fa2155c7df0f9d062e4ad895d056a257c155800b00da254c0c584230b850ad64ac89a4831722344fa895103161f142eb866110320eea155c9570aa509be2d6878904dd0a96155836285330a641a842938b5a09be20c826e82fb257469d851102f90a262128cd119b500fe01f895a84232864108426f83a60daa115cc6b06ed08163bc84dd0b6d050e4af878d10e2050c2b6401792c201d4295820508de1a2c00b876a82fb1e242d684190ba904ae67d8089129e04aa0bbccfb0a0e28640648713040e0dac0e985a30eaa09d43bc83550fe904ae06485d88017002c4ac89a4824f277c2f5400b80160f5c4ae400b92b6002c0368953024e245415285ab025618940ac8950825718bc4aa8571123a19243d94127824e01b44ad800b12a625740ad862503462552093c95f024e1144102800b12a20bec35b806d12a6164c4ad84f712ba056c2ad889f0b9e0dc4313812b02ee0bec48788e10c0a15e40be41778f9a1fdc302895700da254c4a885930d6e156c241889f11fe15544af83810942133c14982c7000a0b7c46488710d1a0e9c17c412b8d6e18bc2e8412780da254c00589550c5e254435b85d081db12dc4a8400b801601b44a9847d12b9002e03689530016257c30385ab0fde25744cb850f02a222343e787e901da25842288087025602dc21740ed92a2062c3e286b70a7e175c358400b80da254c4ad800b12aa248431185710ade11dc1fa86cb0aca257401883ab056a1694325891d0f9e12bc32486470fba0ef407686f5112a1baa005c63d051201b44aa895b12a600242d586cb0c4602c44ae888d04de0eac223895b13fe256c4aa806d12a600242d5863d0c2225741d587cf0fba22ec3f486230d961d6c5ab8d3b18d62da42df8bb700161fbc56885ff077e202436f856501622b9408482f7097a26fc26a822b0cfe26ec3e787df197a35346358cfb0e9223041a3840101921c4c668828901621fbc48187cf0fbe32f44b0846f12a616ac446871d15a233ec5b485530212255c64084231a9a257c4b08c6b02ee258463583771302140409382f082ef08f466d82750eaa16b41b581d306da35840bb8789033222ac01f853d12e2140409344478822220428786110f9e1f7433880ed12da17b448884470a061c8c3b143478f2a0884640422b92aa0d1c11586ee824f049c3b5463d80da254c4aa86cb0c4625443a345498ba6152231bc7fb0f9910b61df8b6912a615ec216462d8b5621e2303c96106e21c122e0c3ed110110b625e87cb0c990fde46082e886e7258422081fd08590ba63bc82750eaa1c5c10383f703a6168c1b982e90f1222ac49685c081bb1f7c37c80dc896f12dc30344fb921a1f7c37c84fa8aef0efc3f08ad10aee2b92314c2e1062d170649585c087a306840d285e707a118864c086178bce24aa1cdcd4b136e257469d85110735183648087b70bd508963c182248bff0b9c3c145eb91ee17a6419884b1009179e0d0838b0e5d16de3bc823d0b7a16da2efc0f90d22107c30d82f30d2d177613a835088ef1fe423b42118ef208421a8c42706a1176638982750bb108460648275042117663aa82070b4617560e9836a86a7135c50c88c119ce33a41ac835311b90dde2c0894084231d5412f82110b460dda2e1c17910c117062c0894119b516de65e89808afb167c48344199ac21462200ccd10af90d464db8717040e0dac0e9835106e50f365d183cd08010dee1b287f7083105fe4a9817f06f50b9e31f82e7077d16c63f0882710e5082e6b3820a83cb359c0f243739ace0dca28ccd670a3116b66b281e48b4735941b945959a8235422c3cd3f0d3d160e63a880e840f35b410342119ada084211dc76f047515f6376823a89af135c11d456b8ede1bc22b4c76f0de504fe09f859487d30fa4412456387d2331a2acc297050a1a9a266c4cd139102460488952879b15641e643bd8c460ef227ec55909f913ce40684f283631dfc0d842f780320bda1a6c3710699043e3e1810e85ab0b544ad418b8306062a2acc11b0ea101ce08d8b6b0af61d444a989cd0f5201ca004c8b9001109f64af804b12a628c413e45538fee1f322a7c7e70f9d0156197805485432df45bf81e70ac50a6e4b088f3121e17ca119c88904650916668829a812325540f782a102960242119c8a9110d0246002824511ca024411944cd899a0e12151c0190545046e08d83be866f200419b450193161cf227fc26f0a8a18d20adc81702b513f6417878f080113c64b084f10bf513e64b088170bf513d63dd899d033220ac34744f3911a1c2a278ca0d09e513362668970897b04fc5e041e98f1e254201fc8ab007e12f206ec1e901b913760cc85e6887325542808675088d10de21c8449086d) (q (ReplayFast.packedGroup 6 0x9fc3a088be8157145c14887690155058e406817482a30a440b98533035d04ce4b0881701f90476142886481b323f413481ca817b0e6c4af40b588860eba04cc4930c6501ee1f280bc8077269403d895d007618b44a9407b92b625744ac807b016a047401d895301322dfc5be860f0c26205c14d8151102e00ec4a984cb12a206940bd80990266021c005828316fe2df4307861304ae059c17a80b101b2066c272849d0fca1f3a0a8c9550e1e23e422e87cc823b02d401d815b12a50266005895f099625445be8737019610ec0ce819512ba07a404c815a816b01ec0058959010e00ec4a984cb12a2258439b843b02ba132405b409988de0dc42da407b8016257c01d895309962544141895903ce2dfc5be81ed12ba04744ae8959010e002c4af803b12a6132c4a8828303ce2dfc5be81ed00f607f4220815b034a0f641ad809880f7257c03d824912b901ee151895d0266002c01d895309962544141895902c6095c0f38b7f16fa07b40b2817b00f61ed423685ee80f700ec4a98b7f16fa07b4265895112b22574099816300160a0c12b816512be05e40d2817b03ae021c0f385ef08da0a841a58345059e02d403d89af01b104764b0837303fa11042378465023a0d6c32a8151091104764ac8441010e02660cf8343023a02640eb4167899625441418b7f16fa07b4150829d08da0a020b2c03b07e2254a0b1c95504922572099c1f703de09bc2784091823a067a01dc95b02661e3c4a8809112ba223c01d859f05ad00ee01d82228267255c4e740a7842a067a01dc03b12be0b7c1f5806d000a1e3c4a8861b038225840fe828512ea068c065802109962dfc5be81db081e107c2cf817f069a04c4463813304ce09940b1816502ce112405342238f1e256c4ac895116fe2df44ae861d0c32088c484890508ba272a111c78f12a2256c4ac861b16fe2df4340845508d6257201dc06d038225843c7895112ba223c4ad828516fa2dfc30e861b0d0218640eb855f044608c44b0854b050a256c0fe803b0f9908c6118812f0196256422a846a846307f44ae888f12b608c412984410076091c1e94253846225744ad895908aa1bdc1e985f909ce1fe4435845a848f09ec12385f8807701b41b287fb0fee00ec4ab422380da07f44ae895508e6088c462895f025e152c406825283831e3c4a8809112ba205c0e0426f84d2255211bc9610be60f5421a82df12bd07ee512844e8123270c0488b7d16fe1e3c4a8861d0c361a0430c840f03f6255c142826f030a17bc4b0823707ca256c0c280b10c7614dc3e782a700a20af4285881305761f32137c95503de09ba0fdc95b07410246048895b0741024604883650f9902461e3895703f611bc4b0895d102e0e0c5be8b7f0f1e254430e861912b60a6c1428279050a256c4b0878f12a2132c20f82df03ae157c139826912aa09dc048427992be2454210827311f2008422e82ea84ef1fec1c042738f1e25442af81d700da103c20f827309f21b9c4ac81f70a96021401d853112a906ce5d181b283bb159c0ee426f830a249a10ac34300ae026441841e992ae154c4ad41cb8c761eba0dbc8c1036e276a0decba303d106de2f389ba836726041e8822a8347094424c895482eb164c44784ac82df23dc0d141618f4e1992083ccdb05120a62082c95508a2235207ec96104d20f12063c2fd0ee626ec33e83b115a1030e4aa84e917722e8c413833b103e041a054c02d12a61b2c31d82690b5602a40058009018d02a6054881712b902a631d802d12a61b2c10a8087005a254c2d582690c761b2c2fd80c31085029605480a50431031e43a87ad0d5a0c3432985fc805b18ec03680fd005a0fb41f5895f018d00b631d81050b3e1564028806d01fa04140b7859f04d218ec19a8087109e02e401681bf041a05840db40c79046031c43e8885108a224c4a88175036506de2cf8834805b0294016416f8b3e09a431d806d066a021c3658215109e02e441a81619046257c0a083f90d4a09dc0e4410580da03f404380510c7609a44a88291025a072c01681050d9616ac0b0895105220a9c0db88750f5a06cc186889310fd05860e4816f10ea1eb4186816110fa036c45f85f10dc619aa082c2690c76021c4a88291025a00b40e580510b0a1e2c0b78175041a1a92016c06d028202a44af802d043103f604381050882270c1f280510c76008c00f801b01fa2544148812d02e608640d8844a820b257412c895a81fb18ec09e80fd0d9616a207ec0fd037a16842ac40c7852204142ac402d805a058205cc0b9018d0856142821484d324644ad42379232256a10bc429063e08da0f4c1a303d20f8a10ac2970522125c4a841d58fce1d620d8c6cb1075041e17e883c818f031c10c40d9820e0d6c06c418b92b21f7c0c541a588ce0ce20d1cba3137e09e41f1418b92ba1be410b41778d5614e43e7406f8212249457283cd00de01b45b4412b8b5e24e2062c0c5042904563aa826e801300244ad40dd92e206942664009801601b44a9811512aa1b2c3118565001215bc49083f5082a10e44a986cb0c4616ac0ea82690d5a21d41de864709da06c43748678801301b44a985ab12ba002c0368953022a255447a8b570d5e2b442c6810915ca2f8c5db8b690c461b2c3d6887509fe151433081770e7a1ab435986bb0256002446780810a2632040d1888d108e) (ReplayFast.packedGroup 6 0x2e8c0fb8d4d02120a444ae8d3b0a76082e0a7808709d20ed438689bf15ca33ec40187ef197a2b4451c88eb021e31ac189899d137618ac17b87950ad22604064894f04ea1d541ca87891156334466d42098742256a103c59f052225420fdc275022907ce14881cf134101fe1ef8389089a1f6203bc20300ee02b403f8441002a0b920bbc59502ee34ec147851883a71dcc30640058162001206fc0df067d002e142800b0a3d05de0e98177041507c624886d682a305444a841e389fa078a0f7c441116a2582009c01306e507b62db895a83d70dc400987048383070416d896081ff002c07f41bd80da06f20f3c00b0fc62582065c00b019505be5d1816e83cb246c34d87c083c72da44a9857b079905963aa871302ca168c0e9c1d306d507765b5895300da201a0eccb6b12a601b45d183b483a7082400981d2820f004c0834115802604520e0c26912c104ae095896082fb004c0be41b180260a4a0c9c01307ed062e00982e8802f004c00b4181802617720bbc01303c90596009820682b7056c4b0415984c225820abc0130c010556009836e82a724e44b0414980261ae20a1c40512c104f613f8960822f004c51140f180261daa076c01308f103662cd896081ab04f44b040a98eae2582053c0130915024e009867a8123205c4b040678912004e4ae88170026256447e804192ba22340c5401380822544009826112b90106004895d008223f440b80d912aa130c09789d08083010442d87cc8083002400984410082021c0338015033e257440b895701220a44051815b1266254c1f680510126133c0538033006a0b1c03c80e90e21029e1d885908127021c054816512a90246009895d04c22542035c84f0ef9019e3f487ce80831fbc009895d00820a4413089508083057404385910012021c220804101461d3a020c95d002609844a8402d92b2021c053401380262564401401381da01b44e1804112aa18ec0a4805107ca110400981ff0e6e25440a1813d0b120354498401581220d0a009c95b0742052400a8951084610ec076817312b601044aa89c300a20f94009802d0ffa024c3e6836500ce03d2016c013029200544a88423087603b4148808700822554016844112b60f9c18b87fd0762210403588ad0f9d024e31d82ed0361004e0a4801512a2108c21d80ed010e01044aa802d0882024c00980f100ce01e416388ad0f9d004e1068149002a2544211843b01da05cc4ad8087002601044aa802d13860f9404a800106fe0c0416684c5089e255431d86a50b5605dc198815d022e1bfc2c2406781da05240208955005a110402883e506fe0c04166895d061e0b1c06c80e700cd025621183e7062e263c1994093802a254404387ef02ba28e200ac95b029203b4043804112aa00b4220863b138601441f2880303120054181830108760f9c46c8093089e238a00ac015099d024e456849513c60d0409081110f31005607681490082255401683e500a2256c2208087100618ec4e1818902ae0054468859f027a1f3407a87f7080e194418780e70682019c3318093012a05540e081530b31055e07681490082255401683e500a2256c22080871006055c227863b138606241f388e282af28944f3835f067a0484088831a829b13d4348414992ae256c3fb87cc81db2574076804112aa254c365863b107503b60a480ed12a2256c04382830012147c0fe84410e6e02c43e687f712ae108c21d88030fde1f3c46b821511390526401895881db256c4a9804112aa052407689590012032c0fe8441010e0a14427819312a601044aa82690162164c31d84030e12223c002815c8293164c0e04005825e0a14043840b08ea164422781a9000a0c120a1c63b0d9616a2076c8170082255431d88fd04d223c206fc84f04290106020895712b61fdc3e6404192b613dc4d2895900ea01044a980510552037c043844107ca1f3426787f7061e03d4046815713b22344073889d0f9d037e4d289590082254c1f2895b04b611fc03a85e280832574020847d12bd02ae0fa80ab01be076c4a840418026200c4ac885f065e2344514895b09ee200c0ec81f512b2217c19780410b72050c22885e3029208fc4ad87cd11ae1f3c0e887f90fca03b410983cb086503b6004845103b207d40a4823f04a20104401895910be0cbc46881cb088203444a88593010e0dc44ad821b0b2204bc01b83c112ba078c446860311e6243c07682f910ba21bc0264143900600240ec81f512b2217c4688441065e010406883710026072c4a885b90b26041422882a5010e0f740ed84cf044205740d28149029a07740c08295083a05640a141dd8a52123c16f804701bd06961f382b30a820c1c0d2414382860b1c091893c83b7236c45141d980820024401895910be0cbc46881cb088207d400980d1145225442c986cb1085072e4a98a31055211c20e0c63b035f1b2c35241a583f613620a6c7ff108608fa059c6910d2e177c1c583128083255c4ad87f70f9900be0fa896103ee19bc4af81eb02960964154814d011a0f7c0f981f103de0e844ab85e300a212a40a381a513b20b0c1f383170392010401789510c1600dc2d483a5113e133c1ae86d1025e076445b80b306ea050a0d2c95f028e11c20d1c12f06b906764a886bf0971065632f892103b905ee252896082eb002449441678f2a06ca0b2c291025a)))) (q (q (ReplayFast.packedGroup 6 0x37e4af82e107190366365845881a300242208087052202e4096808d109e07dc0058a1f0b221fa43e740b78012021c2208291109e04b405c8001131e00cc046850f12b902362d7859f0369019e05b801f12b200242208291010e1cdc16585b308760344033840d0f9e22b403583a880cf007c4ac80090e6e0b2c21d85b30882019c00f895900121cdc165843b0b662e8c0fb81fd03ea259c43a86a513722f8c5db8c6b16d607640ee86cf0d8e2b942d884a712361dcc38f84d5011a1fa43e7408d803e2564220808719f632f400a872f058e257469d890106b2334432188c10f9e28646a68779057e1f7406480d880cf019c1be808c81b309d445d816481a3213c20d840d01a102de05b87e90f9d034606d80a50f560b5c3c640b7803e00241488959010e1cdc06880b10a9e02da068c0df003e256406c832d033e03a4073895d01a203ac42b895a81d70144328830f12be20343ed40df92a616ac3d6881d12b902de0fe8959088202dc21d80de81b3007c00489590e6e0f9c06a874d0a9d03564ac8737087601dc16140d186ca1f32051ccbd06ee160411e840104ea028a063c11712bd02f604b804081470ff40b24097812e02444ad403b920226ec5f1803b1259025e04b89a512b1025e4d28028811b21fc446895c805300a41b287cc8053007c04b8009010e110405e833d0222048c0908015065e0cb4014801f012e021c220801512b60cbc19687cd0ff60fb400f80090882255c0fa808d12a616ac06180d107ba25444af816312b900a6188831900520b0c051830912a20d9c461895c81871eac44040bd803e255c4ad80f3023e25743e689ff111a0d9404689530b5611f438e88710b820da2046c01f0082255c04b80870882014404685ab015202ae4f1833d024210aa054c3ed07ca265c4ae40978fd21f3a048c7f70f9902364ad80510082007c04683e51006025c3fb87cc811b02342cf8041003e179404840979462256403a85e3144a0d943e6409192be0d34100408d92a2269400f80090272257c1488051055207d44ac897512ba2034046822701ea0d943e6408d8fb61e2a020c08d12be2574406809112a6010400f8643111a19844e188af0f9e002428b81f50fbe1f943ee8959088225d41c78a35052e1e044a886a90b8a08a439884c681232574046847d12bd0106046895f003e002428b81f50b3e081c4a88975146a25742a5880d0081023604680910b56167c4344091803e0024228809112b21f7c3e740918a2e07d4220808712ea03fc08e80aa811b255c046895a811f336c4558114811b1fdc3e6405f8b962daa017c957089e017c513401f92b625743e687f903a21f3c0178953003e25442cf8091053608cc304808d01620a1404787e50c09023e4a8888f0b3e1c8c2a1408d92a2167c35486c90fca1172041c1690ec612c448b402f805e007c4a8895d0b3e054a017c20912ae007c4a8859f12b6020c24687cd12aa0d943fd825b01aa03d4047802f0a9617844ae895f0122198437380530f4a072c06c85f7015100be00f895103ce2e8c5aa88470676020c246881f046a256c3e687fb15ca030c20482090ef633444018cbd190200bc0fb825b12b2057406a8c6b0c562ee4084895509d2031c17b84d70f2a1fbc56887cf0fca22441b280f5011e1fcc3fc80870b3e33ec04680870496213c07f821d12ba0a5c15c80910cc217d4354408d829e07b44c0827519b6109c4ae809105361984284808d029e0424572895707ca320414b82850d522f8c2fa8b6b146209142f181a5024a02f2046c9510436164409780370b8a172415886088107256c00f895109ee1f3412d87cf06ca1f9406a80f5010602444ae40838a8e257c2cf820912ae03f42fd84bb12aa0fbc15b8083087e2582041c14b028e072c3188a2c80a7255c1808650805f007c4a8895b0ffa096c3e683650202035407b808d12aa09644ae401f803e200c4ac820900a600bc036829103ee12344aa895d049a02440e0821e805f020c036895903de0a444ab86fd12ba13c44ad845f005e257c0ad812b0e7d020e4aa813312b9014e4ad83b115a218fc00f806d17460cec11a87cd06ca200c4ac815d0f9e021c65e829118d633ec10489570ffa096c57281090b2228e408d803312361b7c041806d010e0a445d18c8112ae07dc246813d12aa2ee44ae8d3b029e0c4c163864509d20aa43b980910fb626745128cd101ea26fc047862b13b6014c1ea823712be35342968210810707bc2a3895f07d6020c4aa813312b9020e03682a9117e052c0cb819b0391014e2a5814301d60b0a00fc01f12a616ac0a9895c803f254c0ba880312b20ec43e681d10f9e1fa43f2820b05220d942d5895d012213cc33088cf12be22e40bc801f0ff6256a00fc0910106008400f80190b5608244ab83810b22025c4ad8037015a0f9c14d85e3000205144b680530d920bfc0bd883a84172554099895c82eb05d4401895882eb256c109817512a616ac4ad854713aa35345b482090aee0574084820b09c62572105c4f7044a1e0c3f78ad119022e8c0f78087123622fc2c88c6b12ba34ec09681a90dbe09243228b5717720e44105421392aa09644ae417592b62da44a98209190205d424687cd174625545dc88290ff613a41da87cf15ca1c343f487e10ee626fc204877b042609b4385888d12b9084e2468bb912aa) (q (ReplayFast.packedGroup 6 0x254414887cf0e4a0ea4456806680b3254402f812d0602256416e82e1010e05b44ae888d05221f3c3928063058e016416080cd12b600dc0d386dd09a211a4028810b064a215c25f406780d6018e0438a3912a1017e14384c10602256416e82e100da021c4a8816d12ba22340b9829103e6086402f83eb12ba254404e8937058e1ca40a08521072e0e2423e83870b09017e1a183a906b6163c0d681b507660f3c0e68655014d015e4af895b032a255a027c91303d900f62b5823b0b7a248a01dccbd19a2135a01cc95517721902016c77300750096012895c80572d544a883f308c2074a012c02500be05644a8402785e214f44c14025804a017c4a8802d0d961b0c4ac805f12a2002401c87ef004a00b436580270882021c38d888f0b3e0474015884f043625d4069805708160014097844f06ba1a1c24f895b00521a5420a85d3110100b6012871b12aa009c4ab803c804f256422080250fde017c4a8888f0232257c05880ad015e1cac01680af004a017c4a8888f12b202c40048441010e167c196843b131e0bbc01c854d132e206401385a710c6047404181bb01c6176c0d14027804a017c4a8859f12b233444cb88b9115207444478009004e02bc196898f0f9e1c6c5aa87ef15a20fcc423869d174623bc0f28c811236267c65e84cb00de1fd426b895b0eea33ec08c8d4d12be237c082822b047a336c0c088ab19ce33a429e87e50f8e155c2e6402d805625540fa811680570024220808712a2167c44787ad0d96218c08e80fb0d86265c26d80e3030600e40978591010600dc2ed835c804f27fc4ad402580be256401280cb025e00e4243802512b2002c14281fd0056254c0368441010e017c4a8859f111e00b406980cf03d2009c16b817f12bd00e63f487ce804f256c0fe806d08820a14038800b0876013c01387cd01520dea012c05f12a200e42cf802b111e0b5c4cb887f06fa256c02f89510b3e254c08e83ed12be21ec4ac8441010e1f3c3f48759019e00943e683650fee255c028802e80b3256422080870686005441c402592b2254c0368441010e02e406d80a5109e0e341c9820303fe0fe420981c5033e00944ee403d80b21f3401e895a8073017c4a8806300be25442f2805f12a225144aa8953029611440368959005618544ab81f508820df404289490f1a08044ad80c500720b1c01e87cc80c717944af4059812e010201ec3650ff604ea015c95b0056255c3fb87cc8057017c4a8802b0bca257a015c06700561fa43e7402b92b2254c0368441010e017c015832d12b6018c427821b007a02c44a8857d041a028a01ecad1007a0244089403d92b2254c03680630882021c10d802b065a0fac47780b100be254401e86bf00b2017c4a888ef005633ec03181d912a601b45d18b5507e6246c4cf869b16d611844ac89750882021c10d884f19a2256c196859f111e32f418980910a2e0b1c3978955176e00e405b877315ca183469d828b0a0e160c50c82f7019231ac16b8d4d0315019e4a9806d03ea25540fb88ef01622e8c0ec8b6b00be25442cf8b55197a08e450f80670ac21b0c35a86c115a22b941c887750d9e33ec1f98109027e0a2c0de869b0b06141c63582f70c8635343e787dd1176026a02cc3e70b22027c05080588123254c1f58959010e024402880a301de02aa05bc7fb0f99028e4a983e700a2028435e403d92b2254c0368975010e1104427805f12a2167c3548863041a255437e803c80c723bc058895300be25442cf8297018202fc43286a915a22be44aa820d08a2052c0c7851b048600f601e801d012d00f64a9806d03b2207c4cf81dd081225542748ba300be2d541f98bb90ee62404283814f02962dac2308cd112b60fac4a8859f111e32f428b81d70092237c0df858303be276c31384d70aae14f43bc895300da2e8c1f9877312022dac63582210c8627fc1bb8c811a9a2b941fd81068057254c1f580b112b21104043805f12a2167c00a802b052e21943548955041a045c228814b007a0de4031402b92a601b40cf8959010e11041a1801507d602c402f884f043601ac09780490056121c20e80a305c203a418d83650f99028e16882d9026e04c404f8321038500ae050802b026204d40c8409b9a76028a04cc85110ce1f4202fc95900be0a4401a80b6810b0df440680c680bf007c4ac800908820a44043805f12aa07d42978085012d02362d581ae80bf017c4ab822080cf07f45f181f7001210f40c4859f143e2b94568810911d6078a02fc01f12b200242208291010e1cdc5d18cfb197a019c04680c30876256c3f7831315a218fc19d823519a21f3c3f488ad113a0ea41cc872f058e13040358bb70e1a026c04e895d1a7607dc0fe80cd043231ac4468be3035204bc36f899f16ae10f426a8a190192017c0c98d4d101a0264350405f88c2017c49240c392b20a4401980b7810e0ec40ae8590811b007c4ac80b701be0b2c01980090522110404380a5017204b406d816b04ba213c10181f50016023406183ed01a206d40d588930ae60b5c290895f05c2256c0b889530f5a036206fc959003e02dc004808708820a444278203014a036c05c87370586039c2d585af0662254c0e3820d01be007c004829112b2110404380a5017204b406d816b04ba213c0fa81f70e86140c4ad40df92be0fac06f40e781860fb406f864312b9) (ReplayFast.packedGroup 6 0x34ec67d880300022dac57285b103b200245d181e5034232f448d899f19020094635862b13b600ec064895712a60f7c4e1810912b2021c2208cd10ef209d4014873702da10ec00a831d06b627bc0aa843700fd00a66358bb700022dac2d88007100632f40048cfb12a22d544ef80a319b622ac04486970d221e8c052400b90062564012800100ea002c6a5885f065a072c4ab85528017200c4ac802500ea00044ae80070016320463f827d00620b54458400b900600940048cd109d200044a989c302122e8c0ec8b6b15ca16c448d899f0d36008c00e831312ba00844ce81a1000e32f469d8cfb0dca286406487130016240404b80730f462b42005c80319a2008c00e831312ba00844ce81a1197a34ec67d87f50ef209d408a88ab19b626046358794800f200c4ac8955007a001c00e8028800f256c00387fb0f99001e00081dd0012076440f895509d22ee45d18b6b0086075c01e8957004a011c51e8b55108e1cb43b989bf08121dec4a8838b12ba00fc4af85111a963204401895919a2256c65e8d3b19f62b9400389df18d62f8c005892d11be020c01c835312e200ca023c043007a255c004895503ea200c4ac8441004a00044a9895d146a145c163895112ea16742cf82970aba0aa4028847a8087255400c80bc807f00f44ab880312b200944aa800110be0cbc19681ca807b256c42b40398f2a18ac66880b9002500ce32d80c9015500be56880a0805b00044a9895d07da0f7c03d8056804f00045b58009174633ec0cc861b01f1004e668803e80172e8c4aa8bb909d200b2003c055001500160048ba30cfa15d4003892a800300944ad8009000a200c4ac84410e6e00040fe846f0f9a1fdc4ab8423087603b40ae807680030014004880312b20a44000801312ea07dc046400180261eb44ad8013000a200c4ac80170fde1f3c392800912b21cdc04384410522256c2c88a39006610ec06a8343002a0004035892f03ee21d402f401780121cdc2208291004a07d44ba822d045e0554196809512ae1fdc3e6401390062564002802512b6255405b85c3084600cc057895706be12d428a400797c6270c5b44005934a256c3e687f9000e25543658951001228ac2c9811d000a257444f89590882021c4ba821b025e005c0048ba316aa211c19d823518d62544003803d15ca0bf448d86df0996164c4ae889f12aa04744ac84410d9628ac043821b025e06743ba816f09aa2edc0848ad10cfa32f43b9895b0f9a1fdc640862b036e00ec03689570fe61fe467d8cd1004e1f343fb8957004a0f744ac808708820d94058846f00260cb4197818d0ebe1f3c0ae875901ca00ba013cbe30072218c05187950d6a1b0411e815d101609d42138591006e0f0430180810b760bc4013892b04e225c4348869704d605dc23e8d4c802f257c2b78921002e137c25980bb0f9e172435a86c10e9618142ed868902c219b2020cba306ee01c44c04017802e257201ec9ff12b5001e4ad89ff000e010201ccbe316aa2b9417e8951099600245d185eb00720f843ba400780ce256c0038c810fee1f32003c00512ba254400383a311cd001e003895f0182255c023895f004a0f74004800717462d54423833b046a31ac57282fd12361b7c03a800b17c6267c26a838b0c5600f40fa815708c611a41b88d4d02063344043895d12a2227c2c984cb19f601343f78ad100de26943ca8cbd009e260413a842719b6010c00d8009010e11040fa895b12ba0d3c1ab853d051a180c193815f00c1010e45583c7136e027c3e6815d0e2e34ec04e811500b6010c1ce40c1804a255c0fa84510fa60cb40ab80750bc621841f383c90b8d019e23e895c807f07b422b8778802f13843254007800a25744a8889f0b26256c4ac84450fbe1be415789cb0a8a1db43fc87f3119e18242cb820f08aa143425585cd0a461b2400385510c6a0b22002c95d000a11f44af400b8d16004400b4005800a11f44ae40059a9a00143f387ce800b256c3e687f712ae00941ee8371000a11446408c6b12a200245d18b55108e0cec0c3863715ca0bf448d84cb0eea05bc31582350dbe1354568839103ea13a408481690b2633ec005844103d605240ed8cd117c6030403388df177204143ca82b5029e1004027897104ea109c2b18cdb007e26dc38b817700820f1c1e480f9013a2da4154849a801726944ac400592b625442c9802512aa0fd436585030c7203044af87670902030c1b8846f145625544ae889f12b6032c005852503f2057400240c3934a2562060c169030e169a05fc9510e52054205ccba30bd61e5415a8617009d02de4ae847d12bd02b62518bb88143028432d40ab8e2607ea054cc6b06ee32f440140a798d61d244018cbd05ee00ea052cad101432edc14580a081472e8c3b9860d02cd02866358ba312e2179c0f8408599f60814042409f8646011c1b0848e813b0d94450409796d616c44a88b57012d026e5d1810f03c61e54310822a812f254c5b5878f024d024638b8176811309ac4ae8d3b0a220f6c2c381b0810b09d4013811481072e8c2f5816680e3179c2ba4025804a1f7c3e7406d88820e7a033cbe3174600e4306877f0db620843ba40639182022201ec95b19a200f202fc0d912a9010604b804080b325442c58059134a2564211843a80b301643ef87ce80b325442c5895900b20c5c101806d010e))) (q (ReplayFast.packedGroup 6 0x26fc204877b100632f41ac8a1901920434640801113862f8c48087f50ef209d401480250002254c2c584230019007600e800112a6256c3fb895700a21fec1b280b1054e215200ecbe3003a240456887f50ef209d400788ab19b608ac49587bd176e02f200ec0050f46001a008c0050006256c0038803197a009469d800103ba07645b5895312ba00245d18cfb12be3534635801100320d6400e8ae5138616c45f1891b1202129c4df84d51182018c06487cd0fee255c64080510f2a008c5db8cd1002609d43d1875515a222f41ed87bd0366336c4558091022a053434b401d93fe256a008c00b03ae257c0028007004a00044a9895d0212270c00e801b025210c44ce8b5500222edc01087a315a100866a68d3b19f6000c0048ba3000207645b588470e5a246c4df8be31202077463584a709aa029c0648713100632f4460895b08c224b449580a9047a09d408a865b070a27fc572401d800200944a989c3000a001c3d1895b13fe0004012895312be002c163880312b2021c1ef895b003a2d540b9858b1472098c01083e70fd203bc02987f70fa100765728d3b19f6000c0048ba3000207645b58ad105ce246c4df802512a6270c5f18901000a077463584a709aa029c0648803197a23044af800b058e01140118bb7029e04240eb8d4d12b6001c4ae84eb015208f413a875507b60e1432d81150122214c4368791003a14f43e786970fba105c3048337190100464018959004a0004008402b804a00044a989c30f46001a011c0250002254c1ef880312b211fc00840219006256414889028023012c430400d9006256421d8078800b00144ad87f70f9900164ae888d12a231ac00680050022255a002c005001600244018959088207d451a40059a7633ec401800103ba00245d181d90692246c00189bf08121dec65e8b57176e008c460803b019232043ca8951004a254c3c78b6b000a32040018009174600040ec8349123626fc315802512a600ac01087948057200c4ad8cbd105a004a002c275001e1fbc568800513fe256a002cae50212270c002804117c6037432d4023800600940008953004324044e18be2802300941b8880312b21104000801112a500364a880090522200c4ac802502da1cdc0438c8100062e8c00081d90692246c4df8c6b0c56254c4ab83e503ba10243bd8173001632f469d8cfb00320e2c01a81cf00920bb408180bf13b601a410683cf00760cac19180c91386108c14f8be3087624043ca800d00460f640fb820313de1aac314830f00fa03bc26080d703aa0082011c80312b2021c0008953009200941f2895b000e25744af892101320edc05a400d900632f44ac80090e6e00944ab8423087600044a9817307ca0bb414f81cf12b6040c01a804900d20c8c1e7801b02da34ec4ae8023001a200c4ac8441004a19541d980928047257c6a585110e26334404240218a6a1cca008c7ef00b1003e4ae8d3b049e0f6c4af8d4b02f9000e005880312b2009400089530e5e0044081800f12a205cc0b68291006a0084003800b0e5e040c4018959010e000c24281b912ba0c2c06687e90f3500864ab83e511a60bb41568216803b114c003400f804a0024005872f0002254c0dc880312b2003c0ee81d909d22edc3d08409002200744e18be319a23534043882b03ae257424280e10fda256c29e85e7000e32f469d8b6b174633ec63584d514320324389802112ba002c00383ff0dea1cbc081880312b2021c18587610e761ce43f48037019a167c08e402192ae320431589db010a1e542f487ef15a222f401587fb0131007600e895b000e002c1ff870112421fb4089882b037214f439785e709d2200c65e8959004a34ec000895319f6334428282d515ca270c4ab8c810c8a2f8c1f28a1918d6032431589db0ef209d4014817302da098c34282ad042d00764ae895b0062257400384e100160ffc4ad870112422f3c012800112a60b144e184b304aa13bc32c86570b5100561f2802c802300944498001001620ac4a9895d111e02fa007c00103b213a45db87a1133e2f8c000895313860092006c3ad0049002e0008953004a002c4e18be28017256c00587fb0f99002e0048ba3000207645b58ae50b62246c4cf869b00460074189895d004226744018cbd1a7633ec0058bb7001a003c3fb801118fe0b4c3dc803b01921c4c635800116d62b94004810910062574010801d133a32f469d8cfb19a221443bc8ad1117a09d404d808e8023002c006800f02122b94008800b001a003c004802510062564043844108461cdc21d835f002900463fb8023003a0c4c668895d004200744ce8d3b19f600245d1800103b22dac2d8891b133e1a6c4a88bb70ee6001c5aa89df0c1a141c05380c90e26200c65e8c6b11821de4428827515a2045414588ab0152336a007c0250002254c4e1810900122e8c0ec8b6b15ca16c440189590882255c64081e507ca003c211873708760c744f783c3078e03c2007c95d004200744ce8d3b19f6200c0d08cbd00122e8c00081d916d616c448d899f18d618ac4ed803b01921c4c5db800712a22d544ef80a3047a09d43d1802f02290036005880312b2021c011801d06261104012800112a6352c6a683df001a35344ae8031000e257416a88b0801b255c02882df006600340078011060615044f0831506ca0484476833c8067) (q (ReplayFast.packedGroup 5 0xc004800116d62e8c007802510062564006832f0002254c19689d9000a000c005800700122e8c00889ff12b500465728109055201cc568861f12ae0144518806507ce0904045400f976e1dcc1a482e700562b42006c80312b2021c006880312b2002404380030016001c220802500022dac5d187cf0fce2b441738773176e07d40aa83ef015a26345aa8461072223dc298855e801b000c004880312b211040128001174625441a48773176e07d40aa80ad131900164ad8007004a000400a895280071f34668895b00160094000895306ca1fdc3fd895707ca0034001818510ee0a9c26982c700ba1d12001c005000e2f8c3d1800300122e8c00081d916d6256c3fd8ae50b62246c4df87f71902200c65e89010fea33440068cfb003a339c67487c90f3a003c084800116d6256c3fd88bd15a2000c0048ba303b22b942d8891b137e1fdc6408803197a24043fa800b19a200340eb895312ae014401283e506ca33ec0298023176e043c49589850456004c13a801916aa25cc32d800112a600944ad87f712ae0f94006836500a600645aa80111a7633ec40181dd00122e8c0ec8b6b0ff62b942d8891b000626fc204877b190232f448087f5007603240288023176e00740848ad1000a022400b800116d604244ad87f71902000c3fd8ae500122e8c568895312ae01440118bb7001600340eb802507ca0d94029801916aa25cc0028803197a33ec00d8c6b0165005e1798c6b004d003e0078275002631ac3ca400f95a234ec67d8803000207740048ba303b22dac57285b11236000c4df84090ef6320465e89010fea00ec064800b03ae001c4ad8011124225644a9895d001e0ebc29380171902200c65e8cfb0456196c63589708033200c4ac8009010e002c01280010032254a00ec10910062564004808700022dac4ad87fb117a2b4469d8cfb03ba2e8c0ec8ae50b62246c00189bf08121fdc3bd8c81197a24043fa803b0192002c00681d712a6255c028802507ca0d94008877904ea00746a5805300462edc087892b0456336c45580890d2e1a444b9801916a900764ae80110a2234ec67d8803000207740048ba303b22dac4ad87fb15ca16c448d8003137e10243fb877b190232f448087f5007603243bc827504be2b44005800d03ae001c4ac8953022a22ac66d8017045500660b98737052207841f38840802f24ac27587bd16aa005c5db400d800207740048ba303b22dac4ad87fb15ca16c448d8003137e10243fb877b1902200c65e8d3b12a633ec00c83591432032400e800112a6256c3fb895700a2008c1b2802500a634ec67d81dd00122e8c0ec8b6b0ff62b942d8891b0006) (ReplayFast.packedGroup 0 0x3e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080424000800000004000000000000100440100000200000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080424000800000004000000000000100440100000200000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080424000800000004000000000000100440100000200000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 53, 76, 86, 90, 100, 154, 187, 202, 205, 210, 219, 235, 250] 0x4000800080424000800000004000000000000100440100000200000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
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
    exact (j2.mp hpred)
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
    exact (j13.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j3.mp hpred)
