import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1656c3298)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xe615c29813) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ea1d432835) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce19c31847) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2644b893) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x63e)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc217c2b84f) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ce394718c3)) (.fork (leaf 0x19226444809) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3446784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x102145) (leaf 0x1161f7)) (.fork (leaf 0x1822844e891) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1528f4)) (leaf 0x1622bc56831)) (.fork (leaf 0x1ae1642b847) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x104a07) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21e434865) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e638c698b3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a2d45689d)) (.fork (leaf 0xe61ac31823) (leaf 0x11b806))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3a473867)) (.fork (leaf 0x11018f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61ec39863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x10114b) (leaf 0x5602c)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 51 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(finish h)⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14f8ee)) (leaf 0x17e2bc5388f)) (.fork (leaf 0xba15422815) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235464859)) (.fork (leaf 0x106a0b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x19e31c61847)) (.fork (leaf 0xf21a433865) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1722844c889) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe619c32863) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1da39452865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021c43786d) (leaf 0x129822))) (.fork (.fork (leaf 0x105147) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x15687c)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642b819) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2022043e861) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba3446688d)) (.fork (leaf 0xf61ac3182b) (leaf 0x12681c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x118a2f)) (.fork (leaf 0xda19422825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e636c69853)) (.fork (leaf 0xfa1d439865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x12620c09803)) (.fork (leaf 0x1762b45582b) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1696cb29a)) (leaf 0x1622bc5388f)) (.fork (leaf 0xea1742c855) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1cc33837) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ca33462845)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x110197) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1021842f85d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da39471865)) (.fork (leaf 0x19a2444688b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x110a1f)) (.fork (leaf 0x15629451883) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1548f8)) (leaf 0x1622b448831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x20238440861))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b633c6584b)) (.fork (leaf 0xf61b43584b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1be2844f81f) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xda1a432845) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x79072)) (.fork (leaf 0x1d22c454889) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 52 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x173ee02a0)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xbe1642b853) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b232463889)) (.fork (leaf 0xf21a433829) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619431823) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234467851)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x18ff1862e)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xf21642a849) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1be33c4f85f)) (.fork (leaf 0x18622c41803) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4c821) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x19631c61883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21d432855) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622b45282d) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 55 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 63 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14d8ea)) (leaf 0x1622bc558a7)) (.fork (leaf 0xea15429815) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1be35c63897)) (.fork (leaf 0xf21dc33857) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1bc33847) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1722d454839)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e6394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be33c6388f)) (.fork (leaf 0xde1ac3384f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1c22844e821) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1538f6)) (leaf 0x1622bc48831)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021f43685d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61bc3686b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be2844f897) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2b44e83d)) (.fork (leaf 0xea19431825) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ce38c63867)) (.fork (leaf 0x16224447889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b635469893)) (.fork (leaf 0x1e61cc31853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x6d05a)) (.fork (leaf 0x1d22a453889) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 52 1 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x150870)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1021e43a839) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xe21a433849) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1822f45d89d)) (.fork (leaf 0xd619431843) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15e2444788b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c434851) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x15787e)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xf21642b819) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1be36c6789f)) (.fork (leaf 0x20220438861) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x2023045e8b1)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea35469895)) (.fork (leaf 0xea1cc32835) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1322240c809)) (.fork (leaf 0x15e2ac4582b) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x16bed029c)) (leaf 0x1622bc4782f)) (.fork (leaf 0xb215422815) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1722644b889) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021842c851) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19a2344580d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c2782f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c62ac51883) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1558fa)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf21642b855) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1ac3182b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd219422825) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x12e25449883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2b45588b) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 53 5 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x176ee65ca)) (leaf 0x1622bc568a9)) (.fork (leaf 0xbe1642b847) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d232462889)) (.fork (leaf 0xe21a432849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1c61ac33863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e234466891)) (.fork (leaf 0x1e61ec3b873) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2b9)) (leaf 0x1722d44a835)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023846f8a1)) (.fork (leaf 0x13224444809) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be344678c7)) (.fork (leaf 0xda1ac3282d) (leaf 0x12789e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844f821) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce1a433847) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23a472869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d432835) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2f45682d) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 56 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(start h 4 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x165ec4298)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1aa1742a853) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21dc39857) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca31461845)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822e45a899)) (.fork (leaf 0xfe17c2b84f) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ce39471863)) (.fork (leaf 0x11e23445883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21bc3382f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227448821) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x17aeee2a4)) (leaf 0x1822c457831)) (.fork (leaf 0x1ae17c2b853) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021f43d85d) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21a432829) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e638c59873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x103163) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239c63867)) (.fork (leaf 0x12223c46889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61ec39853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x10614b) (leaf 0x5d03a)) (.fork (leaf 0x1622a453889) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 51 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 57 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x16fed829e)) (leaf 0x15e29c4782f)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23646a859)) (.fork (leaf 0x1021e43a869) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd219c32829) (leaf 0x122894))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b22e44c889) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822f45d8b5)) (.fork (leaf 0xce19431823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2744680d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021c436851) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc78881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1887092ac)) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0xf21642b849) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043c871) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3346288d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4e891) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ca1d432825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2644a893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b235469895)) (.fork (leaf 0xfa1d439835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x18620c21803)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 54 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 61 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14e86c)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1aa1742c855) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc33857) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x10f1c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13225c4a889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1021842f821) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19a2744688b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de33c4784f)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15629c51883) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x181efc2a8)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21642b855) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da374668cb)) (.fork (leaf 0xf61bc35863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ca1b434865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ce31c53867)) (.fork (leaf 0x1a228448889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 59 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1518f2)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xb215c29817) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a232462889)) (.fork (leaf 0x1d21a433849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ba2744681d) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619c31843) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e27c4788b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233464851)) (.fork (leaf 0x1e61ec3a873) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2b5)) (leaf 0x1722d452895)) (.fork (leaf 0xc21742a81d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023846f8dd)) (.fork (leaf 0x18624c41803) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21b43582d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1c22844f891) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a632c61883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2744a815) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21d42a835) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2b45288d) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(start h 2 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x168eca29a)) (leaf 0x1622bc5588f)) (.fork (leaf 0x1aa15429815) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1dc39857) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1dc33827) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1da3946686d)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1722d44c839)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e639c718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19e31c4784f)) (.fork (leaf 0x1de1bc35867) (leaf 0x1288a0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1101a1) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e6f52a6)) (leaf 0x1622b454831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b633c658c3)) (.fork (leaf 0xf61b435863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xca18c22825) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x14224446889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12c828))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x73066)) (.fork (leaf 0x1d22a452889) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 52 6 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 58 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x172ede2a0)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021e42c839) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x19231c62889)) (.fork (leaf 0x1d21c434867) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1c61ac32863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15e27c4888f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233c66851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x18bf102ae)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1b21642b819) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1be35c6789f)) (.fork (leaf 0x12622c41803) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844f899) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x202304588a1)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744c895) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xea1cc2a835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x19222424809)) (.fork (leaf 0x17a2b45582d) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 55 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 62 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16ced229c)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x1aa1d42c855) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23646a859)) (.fork (leaf 0x1ee1dc33857) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xce595242))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1722644a889) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d2394628a5)) (.fork (leaf 0x19a2744888d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x101147) (leaf 0x2023fc778bf)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1857032aa)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21642b855) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x2022043f879) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1a23346288d)) (.fork (leaf 0xf61bc3582b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xea1b432825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a625c49883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21d439855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b4558a3) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 53 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1776e75cc)) (leaf 0x1622bc56891)) (.fork (leaf 0xbe1642b817) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d234464889)) (.fork (leaf 0xf21a432849) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822f45a89d)) (.fork (leaf 0xe619c31823) (leaf 0xb6565234))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1a233448851)) (.fork (leaf 0x1e61dc39853) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x4e01c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2bd)) (leaf 0x16a2944a835)) (.fork (leaf 0x10815d) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19224444809) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1b43582d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844e899) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23a472869)) (.fork (leaf 0x10f195) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1942a835) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 56 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(start h 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1656c3584)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1a61cc2b853) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21dc39867) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc217c2b81f) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ce394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de3446788f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x103145) (leaf 0x1181f7)) (.fork (leaf 0x1c22844e891) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x17a6ed2a4)) (leaf 0x1622bc54831)) (.fork (leaf 0xee1642b817) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1621c418811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10a17b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21a432849) (leaf 0x124898))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e638c69873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239c638a7)) (.fork (leaf 0x11518f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae35469893)) (.fork (leaf 0xf61cc29833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x10314b) (leaf 0x5702e)) (.fork (leaf 0x15229c52889) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 51 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 57 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [8, 56, 88] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x16f6d729e)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1aa1742a845) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646a899)) (.fork (leaf 0x1021e43b839) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219c32849) (leaf 0x122814))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b22844c889) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xce19431843) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea394628a5)) (.fork (leaf 0x15a2744680d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c436869) (leaf 0x1298a2))) (.fork (.fork (leaf 0x107147) (leaf 0x2023fc7e881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1568fc)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b21842c857) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043e841) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3446688d)) (.fork (leaf 0xf61ac2582b) (leaf 0x12689c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4e899) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ca1b432845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13a2644a893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc558a3) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1696cb594)) (leaf 0x1622bc5382f)) (.fork (leaf 0xba1642a815) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc2b837) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3345686d)) (.fork (leaf 0x117197) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1021842f851) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ca38c62865)) (.fork (leaf 0x15a2744688b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16629451883) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1816fb2a8)) (leaf 0x1e22c456831)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021fc3b85f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19a32c6288d)) (.fork (leaf 0xf61b43582b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be27c4b81f) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xda1a432825) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee39c63867)) (.fork (leaf 0x16228448889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22e454889) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 52 7 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 59 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x151872)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xb215c29847) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d232463889)) (.fork (leaf 0x1d21e434867) (leaf 0x123896))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x17a2744a81d) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe61ac33863) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e27c4788b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e234467851)) (.fork (leaf 0xf61d439853) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2b452825) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2b3)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1b21642a849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x116a2b)) (.fork (leaf 0x14624c41803) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b435865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f891) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a631c61883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d432835) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2c45682d) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(start h 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1686c929a)) (leaf 0x17e2c4578ab)) (.fork (leaf 0x1aa1d42a853) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21dc2b837) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da394668ad)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f22e45a899)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e639c718c3)) (.fork (leaf 0x19623c45883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be33c6384f)) (.fork (leaf 0xde1ac3382f) (leaf 0x128820))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023e47a8e9)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17def42a6)) (leaf 0x1e22c457831)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021f42e83d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b63346588b)) (.fork (leaf 0xde1b43582b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e2844f88f) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ca1d432863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a224447889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b635469853)) (.fork (leaf 0x1e61cc31833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x72064)) (.fork (leaf 0x1622a452889) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 52 5 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 58 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1508f0)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021e434839) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1151c7)) (.fork (leaf 0xe21a433829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744681d) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619431823) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e2444788b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c434831) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1578fe)) (leaf 0x17a2d459835)) (.fork (leaf 0x1b21e42c857) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x20220430841) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14227c4e821) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x2023045e8a1)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1ea1d439865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x15222414809)) (.fork (leaf 0x15a2ac5282d) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x16c6d129c)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1aa1642a845) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646a899)) (.fork (leaf 0xee19c2b837) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422644a889) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1021842c821) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15a2744888d) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023fc778df)) (.fork (leaf 0x1c62cc51883) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x184f022aa)) (leaf 0x1762d459833)) (.fork (leaf 0xb215c2a819) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x2022043f87d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da344668c5)) (.fork (leaf 0xf61bc3584b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xea1b432845) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16625449883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d439865) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2b45582b) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 53 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 60 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1776e72a2)) (leaf 0x1822c4578ad)) (.fork (leaf 0xee17c2c857) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b234464889)) (.fork (leaf 0x1d21c434865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xe619c31843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3a473867)) (.fork (leaf 0x19e27c4780f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e234466851)) (.fork (leaf 0x1e61dc39863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x87)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2bb)) (leaf 0x17a2d452835)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x2023846e8a1)) (.fork (leaf 0x15224444809) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1a233c6388f)) (.fork (leaf 0x1da1b435865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822844e899) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19a324628c3)) (.fork (leaf 0x1ce1a433827) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23a4728a9)) (.fork (leaf 0x10e195) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d42a835) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe615429843) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 56 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(start h 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x165ec4586)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xaa14c22815) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21dc39837) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1aa334648c5)) (.fork (leaf 0xde19c23827) (leaf 0x120810))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e6394718c3)) (.fork (leaf 0x15623445883) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc35867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1822844e821) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x153876)) (leaf 0x1e22c457891)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021f43a86d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x19e3346588b)) (.fork (leaf 0xde1b435863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x17e2844f897) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd219431825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c71867)) (.fork (leaf 0x14224447889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61ec39833) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x6a054)) (.fork (leaf 0x1722a453889) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 51 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1706d929e)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e43a859) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d21a433865) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de33c5786f)) (.fork (leaf 0x17a2844e88d) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe61ac32863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ca31452865)) (.fork (leaf 0x19a2b44680d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c436831) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x188f0a2ac)) (leaf 0x10f1b3)) (.fork (leaf 0x1b21642b849) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043c841) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3746688d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca19422825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2744a893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1aa34c62855)) (.fork (leaf 0xea1cc32855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12222408809)) (.fork (leaf 0x1762bc5582b) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 54 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 61 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x14e8ec)) (leaf 0x17e2c45782f)) (.fork (leaf 0xea1642a845) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc33837) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x19e324638c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x121892))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1422644b889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1762cc5583b)) (.fork (leaf 0x1021842e859) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2b44688b) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16629c51883) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15587a)) (leaf 0x1762d459893)) (.fork (leaf 0xb215c2a849) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021fc2f83f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da3346588d)) (.fork (leaf 0xde1ac3184b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1d434865) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a22c448889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b635c69853)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2402803004003004)) (.fork (leaf 0x1762bc568ab) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x176ee62a2)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1ae1642b853) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b232462889)) (.fork (leaf 0x1d21a433829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xd619c31823) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c234466851)) (.fork (leaf 0x1e61d439863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x85)) (.fork (leaf 0x10f1a5) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2b7)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xfa1742a81d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x2023846f8d9)) (.fork (leaf 0x18628c41803) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1b435865) (leaf 0x12781e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14227c48821) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c634c61883)) (.fork (leaf 0xd219c31847) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d432855) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xae15429813) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2b44682d) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 56 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(start h 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x168eca592)) (leaf 0x17e2c4578a7)) (.fork (leaf 0xba1642a845) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc33857) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1aa33462845)) (.fork (leaf 0x1ce19c23827) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1da3945686d)) (.fork (leaf 0x10d197) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17a2ec5983b)) (.fork (leaf 0x10aa13) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ce38c51863)) (.fork (leaf 0x15a2444688b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x10ea1b)) (.fork (leaf 0x14e29451883) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x154878)) (leaf 0x1822c456831)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1c23746689d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b633c6588b)) (.fork (leaf 0xda1ac3184b) (leaf 0x12589a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e2844f81f) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1822fc5789f)) (.fork (leaf 0xea1b434865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16224446889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e635469893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x7506a)) (.fork (leaf 0x1722c454889) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 52 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1736df2a0)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a232463889)) (.fork (leaf 0xf21a433849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3d479873)) (.fork (leaf 0x17a2844e81d) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe619431843) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e27c4888f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c64851)) (.fork (leaf 0xf61dc3a873) (leaf 0x12a824))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e470881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x18c7112ae)) (leaf 0x16a2cc52835)) (.fork (leaf 0xc21642a849) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x14622c41803) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f899) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a631461883)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2744c895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235462895)) (.fork (leaf 0x1ea1d439835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2b45582d) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 55 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 62 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14f86e)) (leaf 0x15e2ac4782f)) (.fork (leaf 0xea1742a845) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe21a433865) (leaf 0xced96242))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de39c678af)) (.fork (leaf 0x1b22644a889) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619c32863) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239462865)) (.fork (leaf 0x19a2b44888d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x108a0f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x104147) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x185703604)) (leaf 0x1e62d459893)) (.fork (leaf 0xc21642b849) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c237c6789f)) (.fork (leaf 0x2022043e879) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da374688cd)) (.fork (leaf 0xf61ac3184b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1161bf)) (.fork (leaf 0x1ca1d436865) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e636c69893)) (.fork (leaf 0xf21d439835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11620c05803)) (.fork (leaf 0x1762b45588b) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x152874)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xb215c23817) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23746d89d)) (.fork (leaf 0x102a03) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d236464889)) (.fork (leaf 0xf21a432829) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822f45689d)) (.fork (leaf 0xe61ac31843) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0x12b826))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x4f01e)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2bf)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x10c15d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e639c728e3)) (.fork (leaf 0x15226444809) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be3446788f)) (.fork (leaf 0xe21bc35867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1422744c821) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d239464869)) (.fork (leaf 0x13e2644b893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ea1d432855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xea1541a815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(start h 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x265a1dac3ad17a10ece4868b6115550ec62f485d4875f145c6218518875b2f244e98a61146d0eae4ee81fe875309a4317417d82fa1ecc5e543a78ba22f421d2cbcb09d613cc050852304010e8e5e181910b160a121d0c23510ba1e943ce439b96ce2d2a181c24506050e4e22d845704010e363ea8362871308445e1438596be2c445ca438380122c6c5bd8ba086ff2f445ac8b7506e10dce4cd8c91133d0dc65a78bd086df2ef404c830d020d0db65458a8d03fd0dae4d589a504050da625983678c2217321b2ca5914c62f721b1c7bf151a1e721afcbc3106a31f4417435d826604d4100435b8c2617321accae915590d5e2e6835588020ffc0fe4353856e307c159435187fa0fec0fe434da0e24202143c2871d890d261438ec286870a1c7604333850e3afa198c2871d7909b61368dd8865f09b46eb432b84da3752190c26d1ba50c761368dd0832b06546e54319832a3722189c1951b8d0c3e0ca8dc4861306546e1427384e636b2183c2731b550bf61398da885f309cc6d342f584e63692152c2a51a950bc61528d4885df0a946a342eb854a3512141c2831a550a261448d1a85d30a2468c429b8536343213bc29b1a1509c667e827104ee33ba172c27119d50b865dc839a85bf2ed41bf42dd979228bc64c8a3285b72f345be892515ad0b665df80b1090e049216bcbc913a6298451642d3978620d4638883285931ef441942ab90721eac40142a984161bac4e486e0854f04a45df429d9db2249c76d42879d72000475d4285841a2f0a01acbbf024a00d40954279811e021a139cda1046a368a0cacdbf1b82064e0c987c1032a2f320c9c193178509be6d78c171b61072e6ed8ddd037b06f40e58bc10fb62f0a136cdcd04aa373a005c00b1b0e35e2005c2a705520a946a682a31a7e0a7469782891a420a1c137827304f20a14136800b20fe41f4658400b801632fa136c26d19990a161428cd684f309e4672427384e633d2137c26f1a090a1e1438d128553353c6af42a79ae6358a138c27119b2081466d427184e23372152cd410486350a151c283053a34b2141c2a3054a0a0c13b827119fe340467c8ced19de33a466e815d19b50a9614d8d0e85470a2468e429d853a0a6c1438d10853b0a2468f429b9a0e000c68442899a2a082c68b428784de0a0c681426f84e609bc679427384f209cc6714279850a09e466a4285850a0a1c83e907b195d0a1e0058cbc850b09b4665428384de09dc678426f84e609bc670427384f209cc669427984f20a0c83d907919590a0e0058cba84f309b4664427784de09c466f426f84e609bc668427384e609dc83c9077195509de0058cb884e709b4663427184de333c138827320ea41cc6534273801632d2138c26d198509be137827120ee41d46544271801632da137ccc504db2ee4660400b976a32ca004c00918ca002a135c00918c6002a134c00918c2002a133c00918be002a132c00918a2002a003c009187a002a002c00517da001a12ac00517d6001a121c00517d2001a001c00517ce001a000c00117ca000a11ac00117c6000a105c00117c2000a102c00117be000a101cbbb176e2f62100cbb9176a2f5a0ffcbb717762f520fecbb517722f4a0fdc00b176600220fcc00b176200220fbc00b175e00220f3c00b175a00220f2cb9f0015078e5ce800a83c32e6400541df9726002a0edca750015075649f8006838f24f400341c39276001a0dac939000d06ce4978006835324b400341a791ca002a0d2c7d1000d068e3e6800683431e6c001419f8f26000a0cec71f000d066e36f800283331b6c00141978da2001a0c1c6cf000d05fe365800682c71b1400341618d12000a0afc68700050576342800282b7001c341800482b3001c340800482af001c33f800482ab001c33e800482a7001c33d800482a3001c33c8004829f000c33b8000829b000c33a80008297000c33880008293000c3378000828f000c336800082870024332800a8283002432e800a827f195400441238ca20022090c64f0011047e3168008823b18ac004411b8c46002208cc5ab001104562d480088227169c004410f8b4a002207fc5a3001103f624c800881f7125c00440f589260022078c491001103a61da800481c70ec400240e1875e001206fc3a9000903761d2800481b70db400040d986d60002063c369000103161b2800081870d8c00040c186b2002205fc357001102f61aa800881770d4c00440b98352001205bc1a7000902d60d280048143068c002409f8342001204ec19f0009025e0ce80048117066c002408583320012041c197000902060b1800080ff0584000407d82be000203dc15b000101e60ac800080eb031c0024073818a0012038c0c3000901be060800480db02fc002406b817a0012034c0bb0009019e05c800480cb02dc0024063816a0012030c0750009017e039800480b301c4002405380de0012023c06d000901160358004808701a4002403b80ce001201ac065000900ce0318004806300d4000402f80660002016c031000100ae0178000805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xeda279c4f3179513a62748bca89df13bc5e544ed89da2f2a278c4f11795146e28d8bcc8a3314645e645178a2e2f322d6c2670b59083e1078bc283e707cc5e0469b83da2f0203bc00300ed07a60f48bc08d2b07bc5e041f183e22f022b6c56d179d159e2b38bce8ad715ac5e745698ad22f3a1b0c2350f39001e00383608d2728b45e4456f8ade2f3a347cab117951a364018bc08d171ff45e0468995662f2a343c26b17291a165a78bd08d072d245e8468191422f1233fcaa9179519f65a88bd08cf72d345e8465996962f42093c127177d04960928bbe8b9f173c5e842ff85fe2f12180c301178914be10586e08a5322745e242fd91322f12004c0090cb10bbe294852f17b5010602086a717810a6e17e82ef1ac6365c6bc8d7d1ace353c14d42ef85de358c6b38d4f053519e6122833b060919de5e2889b1906227a0f5c1eb17810ee61dc83bb03f90a165e181c503160a122b2cbc9145a325c2b246759786061410d82168ce72efc1a38055024919c670888411c250ece1d98bca8cdf12ac0fe466d801218e432c412b82562efa335c205128e1adc34642c9978620e4164462f8c5e33ea1f6c3ed208919a61f6904285df0bbc6c141cb8396349a30bc6171a69199e0588347055919961488c190529198e7be8a171efd198619f848b024d197e4a88a2e8cbb212411f8203000a080232dce9f067e3a7232bce6d1c96394a32acf2b135a3cb2329ca1d17b919465de810318120402327c8ab11351636590858d1799192e1cb851a8c9301745df46479792296c516464588f22f241d582dc842b08545e1464396be2d645ee436786ce2f4231ec0b10c6f186c156443185760ad21a7c69712d50cfe19f8bbf069e23545e1433f867e2f12151cbc506220bea141c43117a109ce0bd852a82fb0814346417b82f605f45e0426f939227140ff412f977e0a9c601812e84db116422a8bda832b2f245188c9b1459002e137863704da06541448dbd04e6002c6a782831aae358c6b5400b9ac60a8c6b78d850016367a31bc1c11bcd09be6fd8df90c6e37a41378dea8c6f0a246dc8319065e0c1e0e08de485130c1c31b82ef1b0a0a241518d708c6f366c1778d811af10bbe1448d6d1a9e0a6e1388d52851309c41418d5884e30bbc31b863d05120a6c31782708c7b072c69446378c2e34da317cbbf19ee017467c462d9d56001c756462b9dce0014774462997923bd44a88ef68c4f2efc7d9848b1f6117462e88bcb202e2c3480a45d1a02a149c80b43ed87da41042dd903e87db2f2c1f690410ba240fa1f6c3ed17a10bc6830826b20c50a96834800920d50a8e1418d5d054a185c1518d3a85070bc431381cb0505189e30b8d388397348c5de809b1a4907066ed81c11bb6072c5e287e11bb907065e08ddd03822f3a14ecedb053a2f341cc8ed88c4b2f241d581ff129a28b2311cbc3043e188602783888c2f34c40598d3284230244043420d9786083404282108c2b090c100460387220ee41ba452d9ff214b47fd45f993e62f1a165c24117b50b1615a82ad0152080416582c517b517be2b080a9040117ae7be8f7f08ba28945e345d380ea01bc14745d18bd6172e2dd8bca8b93174c5e845bf888e037c22641bd837a1f845e245bd93962f222ddcb650bde2f422dbc247049207f2191c8b706462f0219acbdb066a0aec15945af97fe0a4a2d5c2bd02e60a522d4c5f505820a422d3c18f05591696124808680bb1af402e8bc28b472f2c2bc84a909d5168629185250401167e06880d303f9167626084bf03f9166e2ba857d17b516664da89bd0405165e5e3890d1482271c5b0859593ea2f1a2bdc5e7094e17622b8caab179515965198bc88ac30ab4159808b0a9f0afc100454d8132040a2a3c30d064e226a2a0cff915da3fea29dca21144e080a298ca37179114ae1478bf90525149e2bd8bce8a2b05d41e2451390562f0a287cbcf0ada31142b34509979614940ba84f08a0f2f341c7852309fb146c60e8514883b0fd420e44f794b6299c5ee44e3871e119c22443e78c260f9a26fcbc913be28b21d5c9df075513765e287dd10c2226a26dc94903fd133e5e489dd099d1346823861f2091133e4a48a2e87db40fc82083ed16d22f1a266cc1b042500e601c8bbc8997385c71642c39cbe0b0c730412d825a2efa263c9fd178d131625383b0877b249458f83bc89872f3c25984bb8b16125a17dc2fb178912965e18217183a0e2224dc7dd0f4e1e7224ccbcf0aca31542b444978aca2f3a24ad02904ce40aa249c945146911767be845d1efd12467fc8ffb15e62bd4101448f825e2efa246c3f50ba111fe1fa85d282532efc600812888fb3d3c7b2447b9f7a09947df4443a096110a239c4b30b99119662585d487c30f8482a444387c2414a1fdc3fb178d10de5738ae517b910d63ea87bf074110ce5bd8b7517b9102e250840a8863175c61a85cc86fb0df44888bca88432f3456c8ca515b910762f385d0882f17b412585d2882721543ce440b97a218441d843fb885630fc21643f1907620fc5ee43ef9ff2149c7fd43eda07e17fc82043eb934231c44cf43e7849617621f0d04f04d241421eac94913ba23ec47c43d390c621840ff43cd979225141d64217842e2f0a1e5c9a713522f721e4c92717990f1e5e087fd18fe1fea1e2c4ef187e13c21d8cbd104960ec21dec999192a) (ReplayFast.packedGroup 6 0x2ef418f854c8e8b0e541ba474382ea07c220bc41717a11d06131826103f91cfe1bc83748e7b086c10f83928e77062c35047398436087c10047378132109a27ec4fd179917fe057808d0da116ee2dd85ff17951cd65e0831f0e6705b40f5473188f2294c5e3472f81322f1a396ca87151207fa395ca87123a1b0237acf8b1f1a11747b88f531eb91bce5e38a410b291bbe5e287d711561a02304cbc50fca0bf21c2cbcd0a42182428d426b948a09ac46183848ddb2ef40858bfb02091ba65e6861b031e1442373c095020d0cce7e68fa906651b967c18f948dc73d647b946e19eb23db236fcf311e8d197614e8f1a8cb73c1c78d462d9e0e3c82314c62d0c51193e7328e788c83399473f4335866a393a31fce3b1c9d18be71d8e5486130c2471641c183823822315cdef1c1117960e08e028bbf37bc701433186621bd47cb433186621bcc7c2433186621bbc7b7433186621bb47ad4331861e1ba47a4430f85d2196c79942e9853a18ac78e429d853a0ba418783311d9d0a7614e8f0885d3174417486e71d2117462e886e51cf5174624d86e31ccd126e19a86e11ca10cd619a86df1c790cd6184862f1c5d0c7661a85e50bbe0cd2184c2f5063a386217ac1c10612381213cc20b00260d4413c41c185ea07046f8449583922f140d881cf0c9e2f02043c20b01a2023c12e80868827210c11b865c873f1f8c54182350f7e1ea42094381846a2a24430849a869b19041cf42778c7e0e02138c2711afa09dc2e88d9285eb09c417a834d1afd0fb624a83ec8def1bdc1f646fb892a1bea394c6f70df51c9e7fb90068e4b3fd480347239fee4012390cff520091c7e7e98fe48e3b3f4c7f1471b9f420d2238ccf7b1f211c5e7bc8f908e2b3dec7c747139ef23e3a388cf4f1ecd1c3e7938f3c8e1b3ca479e470b9e523cfa384c32b1e250a1e74282868e0f3a1c14347059cb639ba381ce5d1ce11c0671a8e468017002c71246ff8016388a138c6ff04e2355237fcd511ad10a9682c82a4865f415c1524319a0b24172183d05720b90a261448e0c85cb0a24705400b8512002c707429b85ca37ca144c6ff060e0cbc18c829b051236ea37fc2e51bed1bf61728df4854b416c15243e1a09a0f821f6d03d07d91bee81d83ec8cd340e433446f9a06e19a224ad01309291bde80884948c2f403c30b4627a01a185a25cd00b09710d267d7834886873eb41a1447b9f5611ec3138fb688f711ec7e146f59f021bce7b586ef9eae1bb67a286e99e5e196e78c862b853a3c12195ced506550c86769832086273b4418946299d9a0c3a14ec3310c5218ac765829d1db918ae3158eea8c5318a477c42879d320a1a17cce9505f10bae74982ea8c5b3a3c17443318dce0cc43168e8d0cb63a82316c62d1d5d1b9e73b86e59cc61b8e72686e19c721b7e715862f9c2a0c767008309838237b217acd9104ed07062e881c1063a0c246d98d8f05e907060e08dde8ba335ec1a6cd511ac9072e67481ca85e3339c0e542a5869a0a941789066854b0a94837434d869a174417890648ba30a948364495892a409c2e8901c892b125481846178c2e40942e8901a8c2f125481744b98972408c2e890188973125481643498692189c7dd434988f63f1a1a1c3430c4e3ee21a1c47b1f890cce19986271f690cce23d8fc086570cac199829d1dc90cce3158ef2865718a4780432186420cac14e8ee2865718ac77843218c523bfa189c31306420a7477043218c563bba189c6291df90c3e1878313053a3b7a189c62b1dd90c3e3148efa850f0a1c187865b1d510c3e3168eb685f30d2417c865b1d4d0be63168eb485d70d0c175865b1d490bae3168eb285d30ccc174865b1d450ba63168eb085cb0b94195829b1b6e0c4a172c1c11bc509de13b8321061e0be46da4277838237820e5c2eb0c2e072c174827705ca18ba256c4b9179a12b45428bca8dbb407c2c690208ca72a243d4885d06c1122e2458bbe86af2f4430783568b4b2f4430983568157082c05585a482cb08d40e2818b02c917ae7be8f7f0bd6194a36dc001129a247c47c46d9978a06ec15146d784160234043464b979a183c32546038002180a36ac20b019602ac04345af857a05cc2d785aa883b10745e846d3841602bc04346d18416169228acbcb0a4a1452285c20b011e0fdc04343d580020f52155c2ab1781100e282850b05590d6e5e8840306b50c0e5e2830d06051b3e5e88b63150e2d2a1b1c23506c50e3611a838c86d30da45e846cd889a310c227421181aa082c05683f704a20842154c85705511b2e2288c03089507be5178bc883db2f040f68c1303dd04a6094812c878b0f145e54435951a10d2364c89d1789032612180c88d8f20bc5e145d58baa2f422e6c5cd17a1175e2eb8bd08a2314445e646c590622f0a361c8051781109e2138bc68d83000447c46bf84ce2caa35ecaad17951aee56c8bcc8d732b845e646b595b62f32359cad717991936135864c820f041c5de46af913e2f12356c89b17891aae4fd8bc68707299c1c1437580020dd2353ca3717911a965178bc88d4728c45e444eb89d62f2a350c23502c910962128bc6885310a45e3442b88562f1a217c42f178d1276132849c885b10b45e3469d8416021a080c1011779042e0858bbc8207040c5de4105820a2ef2084c109177900de10280368427084c5e143b7800a))) (q (ReplayFast.packedGroup 6 0x3ac0944899963e0b6a3d1cbc5168e0eac3ef86ac8e9f2f244a4872d0f4609b407f83990e9e146a3fdcbcb03fe1cb43fd4889978a2164455867711122f0a44ac1ff06da248c4a486c0912306041c943178aea05b4136831705760a5a445c0b10559222603c8164910f00fc5de46218cee05945e1422b978a1dc433b833f178608ac31048858c1207fa441c1670725220653f8b7d16a521fe45588b10d35070e43e80350b7e08020cbc973032e070c101487d977e04cc053812a846f38447098237047e080243dc48710f302c4223409d83d6027434d4877851a027c1484875826e04e45ed450b815e142a0dcc1b903d521c623c8bc9128a14c2212cbc710e21092439cbc7013210f42fe88719892109a436cbc707ea20762f68426902f292424586a68183030405d83888fdf095410147a38e5a1d623c9c37d102e1b0236ec7930dba1fba3c9cbcb0dba3fcc39388370f251e5e36e87a3103a3cec7a68f350f2d21ae36e87928def1b7437b471b8f461c6a199c81d0f460cca25cc6dd097111ee3d1847a8dfb1ed437e46298f2218a214ec7b50f22072c14e8f2086271e4418943218f220c82384c7910e110b963da82e485371ed414d41c183961ed40e042898f6a0a22174c7b50f22072c174465d83961ed43c8865c866b1ed40e5833489371ed40e5849a861f072c3da8791061e3d1a2f2c1cb0f6a17922e8c7b503961742184c7b503960c2217ac7b503960bd2138c7b5039609c2380c00b0e011ca636e872887db1b741f646fb8dba1bea30bc6dd0c2d189e36e86268e3f207438f471d903a1c721a1c7a306850d263d18fa3069121a640e8fce90cf20747e8437d921e0df45e34865831e1a82181cbc506760c0a42dc395088d214e5e582010b420dec276485183d6011c0f8484f83a2074c0fe484d8ad630ac2b74847858639aa1e4cbc1062206ec0f5439987320f2241fc10917de041a107c20f1852085a41dc33f04960d4a234c46108d22f6a21ecbc7013217f4212443b887610f415647e1978e3d5422e87e09073186c0c882ae906f400480185411fd23fb217fcbc50676033c17f483583961ed417a84cb061219c46ff45698ace31642b44833863e040a418ca61147120be4a5882d94821a92082cbbd020a2fe408447c58bfa1f12415cf1f1e063c2a3f6c6dd1fe61fb439386fb0c4e20a61f086f90886206a40bc943128e07fa29bcaed0a6e2f3237fc0991779002e3da86ff105237f44138817001520a6172800a904f1f446f4481d979e3f242568fca8f6b36bc0bd8db08dbb1b745e741cb83962ef23c8c7910f6a2f1a3d1c7a31779206e82f82a4902f0a6c1444815977a034c188803d020520463388dea901f2f341cb85890a2120365e0803d0af2202e0bc81ea900b2d0c59e86b28bf32f1c3788a270bf110362068405020501360268039006d200e5808aff0405200623a847717b51d0e10d874281e303ec078844c8fff29240f747fd871e115c365413b9b1a04ec6c547fb920215c23fcc0570fef00f401b404b8072012c01b4527961a149a3facbc116161ec41e345278a4e2f2a1d7c0af010d028e2d083ae8113028c04447ab816e08023cbcf4b1ec63dd43cb479f8f3e25ca155cbc110721eac1558c6b0d851fce04786d48fe315cc5ed47ef9fe61c9c3c987eda002400c1f78fe71fd91f1604c87c4846338441188e128fd719c46ff85de8fc33d74178cf711f0d09c66b1827083970bc402081ca8fb73c2c78f47d59ff22c047fd47d3820e011408147d19c22088c709446d9efa11b47bf47cf9782080439c803f0ef11f367ed8fec8f972efc05881248f9338444248e128f8f249c22847c582f20a323e1c5e90bb114ee7be853b1efd1f060bc84f0833b131c0ce85948f7b096c12e81fc84a3093c12881fc8f77029406447b99336323c4ce47b79c22210c70947b59d8e0df476447b386f207f23d1cfa50e623e9a3c8cec7121e3b22290c5210f211e861ae81048f2f1c6437a871b1f3a1c741a187968f371e6c5e6479f98d625c23cec36103fd1e6e1ca84fc8f333dd47c5408981121a720c1c68b03061a323cbc7211fa21e4c7ef87959fe240023c9c7290c4e0f8437c830708860cba3c8c51f17b516162c28bcc8f1f0cec5df478d8faa1f640ff478b9c7e394a2c2c51f0b0a14620d1c57103461a22348c69102f9065e4b5819712e5143e5e785790a1d18065e882530bda173a2e5c6010b951e2630d81910ccd1e1e5e386f10de51e164d989b117b91d7e5e587530ebd1e0e455876511451e0648286da8eff0ac460d82b28efb07fc3b6817c8ef722ac3eb88a28b77179c2dd477997821a6c60a81f28eef2f1c1bd8457085d1dd643187650ec60f4a3b9cbd10c260a0a3b8c2fd19021aba3b7c2bd030a1d2a3b6c7e50fc607fa3b5c1b703f91da647e89170d811d9e19c83048ecb1f7c3ee81fe8ec71a5c0be454d807a15320c6c16d031a1a82375cbc70dd62dcc379cbc7121a1bca3b0c20306d624644d0475f97961a2434789090f5e080a3aeca3d148a10da3adca81150607fa3acc9010d811d5e47f86da8e8f2a043a347558c26187c3414225844a08ac1c9475395d22bac1014751895a127c2598bcb16c619623a7c9010db51d3619f83390d5d1d2e15a8c07056d13365e184cd07111d262f685bb8b7619623a3c9030db519be254866e8a9b) (q (ReplayFast.packedGroup 6 0x2d845e848df9f3a0d0a46ecbcb0ea61ebc35e44af8f520d821a9c33b06a5035e25784b103f9035606a80d703f9236e5df812b17e604b23fbc71b0e3906be06681af0fed23662a08bcc91af0bd418484cb0fa237f2247cbbf02562fd4247406380c6019c14842df86fa0b7a46acf8711a321a47cc847a8cbf008400c8529067e02942b042339482197a038ce110466384a037c06f00ea0a42035c06b00e20a42467c02100320cec2b041a5834a080a462c021003e00642a787ba906f2f2c7ea8fdb1fe61c9c39483e11036110c37c88370c4d048e5e488c705ba290446241218246048409548cd9e56311c79646e58dca0cca463c9cb118d23260ca88c787ea2f1a462c3f5178d136e4a584da8bab2f442e78c4d0ba9230e5df833b025520fe41f8bbc91830a340368292917f394c73448bd8bfa026414b47bb86ba1eea2a7c2bd0a9d22ee2f685d891732f141e982fc916f04dc09c82ef06b91fc62bb87f091672f2452089c7105e133c0ff457b87ea184c2bd48b1848a16a2456c39107e61cfa454c33b0582182c05882b29143035c01b482d9792271c416489f896a1d12299c53317b51f663ec866a862f2f2418b8692913b154c2a4838891232ef41bc888990061bb2441c0ad0d39200e06580cd03f902ce4338fde80bb2ef402e85b50b7217140598bc90e5e2f2411a83ab1296274c351848b089a02c45df4687915e2c1c34340b3910617142da8bc900ba2ef411a88890c762f142e285b90b6a01745de8803016522260ff894b0e5e1a92059c56509162f2416e8a610a5e113404d80b2910717142da8bc900ba2ef439784ce90072f245a387c70e5f2904397852e8f8f2f2426786a512960f4a3d1c0990b2d1d3e5e6858b0a211b065e6858b0a3114d629a8aed17991ae65e3837b078517060928c09024d14be5248a41085502ce059852e88631134620844a87872f1c2178bfb08510f061bd82008647248c3e340fd8296051c07e8bc485b7292435240bb81762f2a10bcbcd0d7231f435a41698162113202ecbc900ba2f1c4e38a4105b9059e0588bbe8137026c5de40039006000c100411380a2080207ec8ab0eca1ab205dc6bd18f21a2203dc00308ce080202ec07b0aba017437f863b178a18c431a85b50b8216e42e385c502ce02ec07e811303162f0a07ec169178a21643b8886d067e2f0c2c18bbf04da013c07e416997822ef401f8216817702ec2c68bc5032601e4146828f064602fc1d98bc30cee2d1459f8b470aca063c14f848b179a1acc49382db088d02ee350816d178205a405d8771067e10c20b4c16d178205c45e58b0b02f62f245e283b317861f5c4a28bbf04da03fc2bf87710a522f345a28b37168e229c45a83830d1e191c21b4167978a05a40b343bf92461b021d9c58304d9044e5e288590cee21b4458811282cf0e4c5e288910d42059c04f8bc10ee20cfc3a5416990b205a41c9434d97920b5c5308317929e189210bcbc517821dd444d869b10b221fc18d867704da160c5e140fd844a085a03dc05d0dfe18ec31886350b6a17042dc85c70b8a01ec2b1874f1782220c1c98bbd01fa04d45df40fd80f61d3c5e08bc9113a115c4a88017001e08d45de889f01fa2ef45e48883113a0e4c22b8951046a2f1445081710f461a84349888909160a3c1a6829f088d03f618b8bc116162f244a88bc5087e0efc03c817b0a2229fc1d98a490d4a2d1c3b880fc87670ecc5e2842506fa15c407e8b370ee10efe3508889053e0a3a18bc31716162f245e2807902f60f0c3b88b45166e2d1c1d985710d4a29241be8424862f1a8418b88890f460a3c3528693149229042458425088e0df416f827707820efc1e78299024d227e5de8bc9110622741c9845712a208d45e28bcb11421e8c349848b113e02c45df489f869a111a1e1c33f05590d365e48235178a2ef445087a3087e2f244a886a514921a4c1cc8bbd002e003c5e28bbf113e00cc02780510ca22f0c1df88b70fae0f0c294834d01fa063c170489f977e2f140938661068e1dc45e188590fae227a450c8ab02e2043a44fc52902e2043a44ecbc912a20b5a1deca610779221e5438886856b0ad460082b084272f0c1098bf30429220e441816982d21a84045828e91072f1442c818101fa1dc23a7c89f11061dd45e288590e9e2ef401f80790d2a2efc5e2885910da22743b8488391062244350489f91362ef244ec33f0c45226e0b6888b863e0a32443c9490eb118860de856a80f72f14310856b038a06dc03d8bc317821f9c436828d116e14a407f8bbe90db2f1442c88ab0ced1dd611c823d04d91d3e5e280fd0d5e221c43f462180fa15aa089c07d00f2044a18bc07d00f22f1408788ab1162044e42881f1010a0e4a087c327051903fe19f888a80bb1bfc31d8bc50c6218d42da85c10b72171c2a98549062e2f0402e86a101fe02ec07e877081ff2f245e2826d0ae603fc5e585190a4e05ec53f83b3021e2f240a6814b13ba1d3a087c0fd0ee22cdc1e98571129624444368a49168e1a9207ec33f11162efa05dc85908620aec05d829081d703f40878bda80bb0c5c5e0823517922f1403c805d062e2f045e288ab10b201e4310405d851e0a340458323017e1e8c13685730226043c2b2848b0726115c5e58bbf01d62f245e2805d009e2f0c4a286770fae218c3ba87630e9d03ae5de835d00ee) (ReplayFast.packedGroup 6 0xe4c5e58359007e2ba40bd8689051a149c20881e900b2040205dcbcb15d202ea0b0cbc102f605e41ac415f938e2f1c04c89c7178e23d40d981a9128a057c5e681a9128a2f3c4e388f5036609340028161178e0fec23c897312e2149c0208c6b079205e45e0416197960d64574817b061a1a2405d852717820f2401f886f0529057e5e28859136e0fec2fe847902b225cc4b88c6b178105765e789cf129608144e38bc713ba23d40cd824d000a19bc0ae878d02be1fa40b08bc112e215e451483731066071c0b7803f13961a820aec94b138e2f1c4ee88f502ba14cc1d5415d978215e44cf8bc10af2252c4e38bc713ba23d4514866b008205740e38372933f25c44cf815d038e2c7c4e049cf90de0d624e5c1810401270648c899c937b113c6038450852b153c14a41c79782093418883af07921f140b7885f040a20ca0d9c1b3038e085a1acc35917950b3672f82cd1cc126ee19d81bb0622033c31d83049373129c2f481d4936f2f345e58ae91232085a4dacd4f177e35e409d82f4935f184c333416582e2059215bc54f056d24be6a789ae836b390472981a4835306a40da821688ff184c23f47c1816224ba1eac8691e4507565e585790f8105660bc890e82ab05645e68155136a085c3a98bcb03aa2f3c30985e9049a129c5e489b713660f54126857b0c762f144d98b4707ea2f241e987c7040a20bc5248bbd10e6026402e837903fa1b545df49b7978e26944e388c7074d26d648c8bcc9367184c1fa85ed074e317420b4857815e111a42ac85510ae07fa4d8c4a70f6926be1388d78934b2f1c52084c68ecf07243b349a382f605e42b841b9978200f40dc47ef88ce28843f7499f808225c24cdcbcb04020dec1d24993977a04d44ad48798c3621e21e0c3c10726264c1004995872e186c43d49938b420eda4c8cbc510b219da4c7c0b1130926361758e691cf9262e02c803b024d262652482dc930f0fcc0fe407f80fe0ab24c2c447189211224c1c7e111a125f61c987fd089a029c100497b82de13aa175c47b05d5072e23d81ca8c5311ec31442f988f60be2383c47b0e0d0a1e23d828685d311ec174465d88f61972187c47b061d13a65e585fd02f213a462984ea8f432ef404e87a08b2b2f1c5b385948fdf1fbc1004977870e0dd24b4c44d0896122c1cc89a092cf3f9c5e683311fe21b743938fdb10d63f5c2a090008bbb17742f1806a92c32f341cb864b012e1442180cbc504a60c34180495f86aa0e9a461cbbf0162230a4adcbbd007e1bb21fcc3f913962f1a4accbcf096615aa4abc5790ad514760c8851c92ab022c100494788a201a4223461d8c1e1874342494186161d9a49fc3f905b90e6e5e889c7073524f60bc830b04a20244146493b97a2274c34146d784b2100405686d68a4b2f2c0bb852509e1206e7ae8f770e321fdc390872907c2206c22186f90c4e40047f880b311be3e2c37a89398cc63da2346c5fd051914de2e58b63051914d629a8537040112b62568bce834b0b0c73440038a6e000a0c1c183034a1a3235dcbcd0d66328435d4937979229044a28530926b1b0c635868c89272f245208492907b229c45a8bdc8d8f1ac441e86c6869b05240a3834c800714d4001493386760acc04582ac81430284279493187a62202462c093118924be19d82ac919f0294467492d979a06443a7449397922984249492b85820aec5ed4929857a062415a4927914a232c340485f90ba217c0ff45999e5616647964923977e033c5de492197a223d4341447b9d160c9c744428988f60a2448e8e0685130a2470f491d9c22384c6ff8c2f1bf9246e7a18f4107f216f45e349178e5a1e7248acbcb0f622434489c67f194215c2488c28d017e0a3a2d8c5cb0b621a12432c247096e2192487c099063e0a34485cc310515037e06e80df0859241e5208a490a5e038421347f9837e1fe213cc80304f124165e586bd19161a3a262c4c517a101ae110821d17b5018e035806f00c60322481cdeb0c562f0470d8e1d0fa237f42ef4767848a1d9a47ec8d111f73e1c7c486631ed21b8247ccbc5061a167c17d48f781320a3247ac3f9178e23ce4e38bc8845f0a4c5ff8294844f089c117839285ab397c16a8e6091e32f1c2168bff085d219e2fd864c86032f1417d8c0d06011ed65e885e90ba91c0e3818e4b1cad1e465e58b630ae11c7e1fc85648e3b0c3412983048e37097c17f43b38b220eca199c71b06650d261a4833286270d2438e42eb85d60c4a172c2e51c3d11ee1448e208667219c38f433190ce3f82195c47b1f063e6a0e5c3330f22072c3da833086430c843c8832b1e2923761908f1090d30c84787447b88f621a21a1cf9f06850c9e1938bbc915b054c46e47bb80421eea443cbbd026a200c0844833877207f433788ac8e6f2f1c2fe87368e871d0c5e047f9819a1fe234ccbbd0d2e1a644198bc0905f20bc5e4478195021e02395c9d90e5506360d5818c8eaf2f445b08a7f16951cfe4e287568da30fdc05780910da1128e25183950e7d09e60068278835f01540d747d993ba221a299c6970fb114b67fc8ffb0a5a14ca477c4a907e60de4301420f841e2f0a426c84d179d1dc63b88bc491db21543d287dd06c11d1e4e287468c571bf431546e78dce2ef2475cb7d0cf923a65df812d181a049a473cb670cf5239625a84b703f9238e42c865891c3)))) (q (q (ReplayFast.packedGroup 6 0x1c464148710933f20a47b1494d90523d82172c2e5133d0a26144899e85f33a0c17c47bd9c3a253206bc24b01ad05863de81609263274c4984969886225a2246c48d17a126ee4f68bc69373097c4dd49b393662f4223fc47f17a11c6e38d8bc4915b055c45647bb803e1eea3c9c14d029e1e4a258c4b113c9206e4dc8bca8daf032c36b44a387e6128a3f4c81b0fc1193e03a87e88c53193c314453f8a7a14fc1ae4831948220c24f3cbbf10ea279c5ed4a57867e0492354c5ed121d1a46354869094ab023436a48d791ae3fea529c35d054d294619383110d5925060d68940941b28347fc49f78fee3e2c4fb4a4f867e0cec17e4a4d9cd219020dace4b036917be30985ee949721d437649f18e263dd43fb8f8b11be3f9c5e68bcb1faa15044f847958e421e52523c4cb0c5d193e19a82c30c9d290e5df887d038604bc10080ad009207f2178c2f1068528fe4c98392936f0c6c19b80068d2b07c45f786949207240c4a645e19e6e26da250cfdb06621fb21d2c139179612842f083a4946b3c2c4a341459b1a05146c54a21979613cc60a84ec8b5f0d0418242e785ce0bf20d5c1ab0b5d18565108bbe8a8b28d43144543811e220a248cff91ff612442a285430c2928e63bc81f302f615c22e0c5c1177d278e4f18bbe93cb06ac4f245c181620d1c2e049f59fe21fb43938fdb1fae15044fa469b8402013c153421d843a1a6a51bc3311fe128d631f864e94670e644c24a1d9bd62f045e18dff0fa22872151cbc50b3e0a8a4a3cf1f1445117e4de894708bd28c61618e68945f171c2da828c9397272c5df4a2d85ee0bf2515c03d03f911ae7be8f7f08c7118c2358bda94033c5c32a8a008dcb1b945e84a299d020be229acff90a6a3fea513ca490ca1216e30781fd06aa216a512ce1b129912362f6848c90af100442b4a239e6a26da510c34705b1287e5e48a4105b928762ef84ca84b3095c12c81fc9437019c03a84309433122c2984a15948207ba4a8c95117910c0e5e280cf0605284e61882ae9423062c3334a0d93de3fea505c28f18260a42504c4cb1c810b861cc82e08c7f132c31f47ef9f0e19a67be8f7f08da1fba221c6690885035e30980d6940f3c3478f47ef944e1fba502cf35136e3d72501c43316a5210e7088e13046e090c4214a019e3e1e5a4ffcf7111a90bae73e82ea93fb132c7208e5293f702c449949f99eea1c6437a87f713ef237c39080b31fe227d680081a18c4e06824f9c0b10ce5014e5e0821f00a607b206bc0d70f8517462e88628935f092c4d749f18e4202cc3cac7950dbd27be2a18545040127b64868b61033927ae19f80ff186202c4157489f87fe227a363c6c71785206e7af8f7111f6206c7c3469b86361a6a4f4c0a711b5279e19b82a693cb09842d746038c0607f24f1c0b10b8127861aa87c28cf3033c186867893b70d7424746f38de62f2a3d7c7af1569276632d847a91ff23fc1df476f8b822efa168ce5f05a239822f7c76f0bdd275e05282008f0b3cac3c28f2c87930f245e549cf96f22f724e5c875025d27062df856092cf1adc0be484988da0804233cf7d08ce3dfa03dcf7d1efe11b403d853a9087210c424820290cb05b443245d78072175a32ec65d08f5246e7be84631efd235e5778af117b9206e22e8f528c070d5430146f98df2110a2f0c5db0bc22f6a268c4d1103521ae268896689df13bc6a788d68397246c6a784ef039520de26888368dbb134436e47ed89a21fb23cbc91b09a21e5a41ac4ef1a9e20d236fc4d110d511ee48d86de853b13bc6a7847b05391c4648d871088fb246c23e41c19a9e0702174cd4f09de0ba232ecd4f09de197219acd4f09de0cd224dcd4f09de126a2f2cd4f0bc917466a784ef0ba10c266a784ef06110bd66a782f484e3353c13844cb89de132a380c4ef0e01002e277800b1c6a39221f0c4d107c1110e2688442936f246c7a5499f89de38ca4a6c4ef1c6120a648d8f4c8baf012401b45cf97a2175c61c85ce8de705e42f484ea83030604350430f89de246c6a782e90dbe1cec18741a189a21bec414419f8b9621bc2124199978e2f2c486819f03fe09bc0cc86f2833f067c0d085709233063c07f48e797a20a0c12b835491c721bc29b445f88be0802437cb6101322f1a320c64105d5217e5e88b6311c51a360b8868c908f0fe44e3842c8fd303a405c82008f6b022c10a478d921a26923b5cbd1138e239a39dc8cd1e2d089e72c8656844b0894113826c8b77179c5e885cb0b76329433d46e584a61ed22d7c16f0e7513be713824d1c5111e67258e57108d02ee05d8bc8879313cc60c84ee875f0164100435981663fc20d4c94d129e07fa0aac35917a102ee0d480bb02aa2f421acc4a717a2184c20e4295872610a205dc1a90176055433e41c797962ba434441b3837e1daa0cdc64f0c51021e05783f7010d05860fe859f06aa1b4a0afc16f0789057637086e482032c7c48c894f0d6e267205dc9c7178e277412681a9179a2ef40af8101138e2f1c5de815f08b623d44ee81b303522f341d780bb10ba057442f40bb938e2f1c126800501320c344a28bcf02c229240cd80bb0d1a199443981710a9e0de42cf87d283370c3404c8bc103761f142d58bcb06b20e4c574817b0d12149c428416192e625c4293804118d605841e44101978a21641e9853301322f0418f85af0f8a) (q (ReplayFast.packedGroup 6 0xfb4152844309723ff47f68fdb11a21f845118f1f1e1606d4175421d8a9208741d9443f977a10fc2138099178d10fe5e48a4905b910e622083c31779005600b8011002a180a19bcb63087d045631d805315e22f1c2e285b50b72171c318863518ba04545788bc701322ef208acbbf1792251406180eb08b6045426f82d7091602c42234115881e0de45e5837701862f1442c8001022a2f2c21c8bc510b20e7c19b81fe88732f0c0d880b1177a2b5c3bf83470402188c01f83b3017e194208ac11517861db419b82fd03fe1cb421c80fe859f1eec16382cf17b51d3e42c81ff0e5a1ea43ce443f93a6220221cc193095d04565e687390e9e13f40c38201009e2ef445b803f0ca201dc18d811504d90cde5de8bc50cee1db4193866b0082194208fc1b10e7215ac34a85830766027c43a89b681d72c1c5e4405395e22f1c02980991779014e5788bc70b8a16d42dc85c70c762f2431886351416014c5e380c306ee282c5e48bbf15fe03ac5e4894505ae1b2c2078b0081d72c241004053884e01b42148a4915f625141e68b43167a2d1c57c8bc91492115c5e28afb13be2514505811f00020e6421c843f072a2f345de831f10ee08043ba86a3177e0d745868bbf007e06c402786610ede01dc3b8833701d6014a586cbc30eda2c7c17e86b3032603fa584c075160f1b2c29783cc96032ef418f803f0ca12bfe15e8a0a95f72f2452482dc95f31a8c245844701622efa57bcbc510b219dc436832701392bce5df80b1068e2b5c0e14af19792271c50f4aef979605e42d14aed938e290416e4ac7958e2f42560c9c715822f42039c61310f50196039806508991fae37e8bc31bfe381c3f54aeb83260ab2571c01f0032029c1c9844c80db01d4036842887e70fcc1ca86ca95c3116c0538133019106d649786fd1c0e28940da421d843a2f0256fc39510f12b765e889c70cb10aae5e087d705552aee55d8bc893d32efc09989e891af235c7fc46958d2a2f02500cf6914012b6e5df8d7902761792553cbcf093e162c2b647599e0623e2361cbc10fae0fc436146eb978e2724375469d923e1d6211bc0910d3908c67088e13046e2f043388bc304622a9a56cc0b9012e0aba56bc1850ccd0ebe3bc809d075d24ee5e88b7d12752b5647a845707852b4e1c983c2932f11342458996810b021405a82ae89eb13d45e0480d97820c7c40649e58af22f3a393c9a91632267217fcbc5061a091417f44cb9ac62ef45df8d7902761c9a0d0cfe903422f3224dc92f0dfa381c51285df0996279471b849b05861902567c84f0cf1245648a8bca95972c2c4b54ac78c220e9a562cbd116c22b122f9c3d30ea90ea62f983a88c6f064431b488b82f2222a562c72d0cb12b062de89c7151d14f629c853d10e9028605084ea957726fc4fc4ab9819a00da559ca7f17992ac61e98658955f11f43894a9d8a9e2a72303cbcb0f4e2a0c2b842c18496181c16082b2955b2a645de421983621ce410c4aa58ff207f21a7c34f033916b640182a6850b0d1c14243e987d216b241ec32715491b0e41e86c2922b2dcc48a4aab97a221641cd491597962c2c48a4aa996ce29d2031c54f00c60802123c24702c91b065e681910d812a9e1148200954b242c0874a1b943608021d1c3470745255e0d8895694fb073453e4aa3812e02dc1094aa19156043a54fc17706b92a760c282b8831b095c0c647eb8fd62a6e4138a2492c32f34307896095332efc02d834715092a5e8048626952b061c3604a938126042a031c09300c52a46070854e8c1b18345ed434f9936272413784db069d2a3e1258613074d294e193810290ab22ac42a86ac917f38fc45f82ea8fd718ac51287eb0f79257e12585e902ca184c4af420d977e08345294a798c76033c53c4a87979605dc29580b909e129ee15e8a7a950b2efc24389e294fb07140fe4a7b82ee14aa53cc1c906821c7253bc85911561ab253ac67b194a1962539c2f70d590be673482f894c721a4531458d8b1a2f3a4dacbbd1ac626d2538c8df0cc63e2a3e7c01b003200743e749d99e721c42479c63b11e62f424b5c90d12d525d6486897491f33c5c32a89d890171f941378bc889eb0c7c40544c784a223e218cc57902f217f427a42a586320a920cec19d032e131a537cf87068506b606781ac94db0fd4300468996062b9434447ef8fde0d0a080c36b0202080a535c8dd1e4529a61aa885b0dab098c36a4a11898216741aa888293e30e7c0ff479d8eda1e72498c03d0ca121960db886487cf17b41fa83e691cf11f44a689f082d3184c0b448578c260984508440597920d34498412d977e032c096432f880a10542264307860e0cba2d7c61310ad0d5e30788e706ad06b618881ad0b5d299613885de94c73c8c52fcf39129928d651a8f5c94bb17b404c829093f327e45e44a599e0620a247ec6e311f928c61fa826d089927e65308936825b02b409649ed933e27e24f2ce371c7e18bc518493d9eee3e2a250c6e30dc23e1c19583430941236e05888da8477384411d8e12905318b432a8a228e4f38dc24d82c303350e960998137026a0e92355ca41134a31d435540a5804202942b040039ff2000c7fd41a1866220dc7f883ef20021c9c0d04707802a003449e42798026005413c43218e0e0c82143c28706411c26383870887c30a1c384431987c20c62183c3e1060d) (ReplayFast.packedGroup 6 0x2ef401c81790af20c7c0fa803b05c10e760fe808d17790dd64458bbc85c32ae45df42218116084a04ecbc9128a08842e385b5005202745de831f013221dc52e85c517921a94397890700ea0dd45df4221905a2f1a04ecbbf013a0df411042df92aa084a13bc549042508865e489c7178e00a42e285b50b8e2ef418f809914ba2b5443b806d06e902765e489d3138e2f1c59a8b43005200542e285b50b72171c5df8bbd063e026401886d7113621dc4d181b303fa200c2938b0b007a027451f851115a9047e5e181b10b161ff4311822082231b5c1624031863e23da014cbbf0c762f14018837d005215e42938bbd0aa230942ba843710b200542dc86310c6a047c5e18277143e2f1c2b28677014e122c193803d019a2ae43768137022228c213bcbcb1792271c5a18bc70f221ea41d58205014d047e0148551002a06bc053811e84432f0c39c8201030e084a096c191068e0ae204ecbbd013a1652014c0290c762f1442c80150b72171c5e48bbf025a2ef4110863b178a21640968677064e2f245de886d177e00a421b80150b8a16e42e38a4904ee29045e44277978e078c3fe81b3014e00f406687a084430b744e389dd13be2f1c3b681e304420bf45e580ff1232064c0fe82050e9d04b65df80290b8e1e245e14029979200a45e389c714820b72014cbcd00522efc110812c805300a45df422180620dec2bc80150b8e18ec5de81e303662f1442c867710da029c193800f007a224409983ae825b18ec0188bbf17922ef41be8bc510b200545e58b63073e29fc33b88af114a251434480a7040a0eac3238a0281e31ec43c84029802a00a41028bbd014f171c0f181fd00b900a62e38437177a078c2208bc3025a00c431d80150b8a16d42dc86310c6a00a420c840f00a6017401e888715ae0e4a014cbc9177a0df436580dd05c20e7413b82df0052277c16e80990a5d00a62bc8bbd178606c45e68bc50a8608d40538803022a07f419388ab00521d0c2ca40a7977a2f0c0d88bc510b208d4401811503fa156c053833f0d021f7440640a7977a2f0c0d883890e72088421f80a7012a03c4167459586ba1bb22a1c36d03fe0eac36d451181ba1b2a220cbc300aa00542e38bbd03c607f402e443f977a086c39c835d0873025441f4437979229844e98564825b2efc0968bc7177a00542e381e3058a017220dc9d311290dd61ae801500ba0804401895a855311d4290412d97920dd44e9863b178a04b420d82a9141e159220dcbc5179221644e98b6716fa2d4c54688b2825b2efc0188c5d179a162432580e312c20e5c5b38bc906ea274c5de837d0b8a16e43188635090e22dc09680a708a6285c22d89a4825b121c00a805d04020b14028812c86eb0dd420d8a411791106e5e48375138e00c41be8bbd083617145df80150b2a026c02e86d50589106e1ba85c50b7200c420d843101622efa1bacbbd002a171c5e38bbf03c60174162c3b9154908765e5857903db25ec5e5403183da2544018882d178d047e5e38bc9138e0872018c1ed0ac615444a8863b023e2ef400a85c50b6a0b140148031105a2ef41e1845706e902b6056827886eb2efc5de837515ee0d721bac6ed064e2642162cbbf00a507b65e4894503da20b45e3421d943e2f1a0f6cbc9128a07b45df811f177a17142da821d078629044fc8a1902d1014e2e381e300a5087600a85c70c762ef40f181b3178a2164318863508b2017440181fd007a175c1c9867715ee0c9c2ba8a4a83db2f2431d811f177a2f1442c80150b8a16d42dc85c70c6218d462e89c713ba277c5e383c30eda11645df805d03c6200c0d981fd040a00f42eb839303da03fc3778681064e1bb404e857510e907b60c980970e9e288208fcbc9023e271c52082dc83c702b413c411f8c7616e42da85c51786047c2ad8551178e06c400a85c7177a0f0c39e805d03da2d0c0f18099084d07b65e1895105ae2f1c5e48bbf10060264213881715e5078e5de8bc717922fec5df8bbd178a200c1098883032607f41028029075623b40f6411f977a2f1c5e180150b8a171c02e8bbf022b200c0d7854303f9014e02e81fc802b045400a8bcd113e005462e863b0c6a18c42dc85b50b8a2bc40298115178e03642a8855b0ac6047c288851b012e2f141c98775125a2f0c5de803f10fe264208fc3c3177900562dc85b50b8a2bc408a8bc9002a036408f848b14c2111c0588bbe823f25445e38bc9177a1a8c5248099084d005662e863b0b8e16e42da85c515e2014c08a8bc510b200045e4837507320e5421f89df002a2c7c5df880503261efc07f8884802b317431d8bc50b6a17145788053022a18d43188bbd07862f1c5e1822503622f244a2843f167a2d0c1ba839512ee0e6442c81e318ba18ec5e285b50b8a2bc408a86350c622ef41e18bc7178606c400089771792005421f89df06ea116c118865508b210e47b483951fce3c5c7398f930eca11042a4821d007e080408f8bbe83c71ab417e88ab115e229419f81e3067e06c422a85b90b8e18c431a858d0b060874402803f03260b120f1c21503261acc35a81e312ae2f2c21b875d0c07296c3514441978e11747aa892f0dfa0a246ff8e07144a391450e8e411cb2195c005870314520c84387847d0e2640245e1895717963f5478185410fee21a43908f231e7225347ba8f8b11be02cc7f890010c4e))) (q (q (ReplayFast.packedGroup 6 0x16d400a8bc1004a2ef4550806d179600e45e185c5179218c431a8c5d0a562444576810f06f2011c36a8a7c808f2f24046804714920b72023cbcb18ba18d431885b50b8a2ef42e3852b12222f24576810f06f22f0c1a3842b0ba60ecc056805d009e221c0238388821f2f2c27584ed084e15cc08e847517b504265e5855303ea29f2056cbcb0c9e13b4278837b0aa6152410080b5044101b601c8bc30b72171c214805d0c762f1400a8bc100da00e45e18bbd011a17142da85c7021e2d8c0568109068e159424589e2821f16d42e2808d00da00545e081bd00722f0c01285c7179218c431a8911068e02fc02782dd0a5e0e4c11283b30f6904263ee87df00aa07f41ce8a1f0c8a109a05fc565179232645e18bc90d4a14bc1d98225071101b600a8bc1161600e45e18bbd004a02342e285b50b72171c31d8bc50c6218d462e868b00821a5c05f8b3710b2218c43083d30a561fec000816514f60d1c401806c817f18ec356406d97921f641cc894900022ef40368bcd09fa22dc3768109017e292423a881705de14c45308a4280db252434e4039977a009400a8bc10b8a16d42e3863b178a1f5c13a86d5057e00e4585806d10da2f02036c10f057a0f1c34b844107a61ab201cc039177a171431d85c70b6a00545e080250daa18c431a8c5d00ba21b4154403984ea2ef4012808d002a2f042e285b50b72171c31d8bcd00722f2403a852f0262053c0a6814b12922864571841b11fe0df4036413189b2252c35240398daa18ec2e385b50b8a00545e0808d004a2ef45e58bcd00722f24000837909b220bc4a584e0807309d45e48c5d00ba07f401c820501721364276814f029a0df42a1403980ba09d431d8bc5002a2f043eb8bbd004a02342e285b50b72171c40181fd040a136401c8b3f042e2f244a48299053e04c44838a19079a16fa10bc0ff0dde043c340403980ba07f45de8803011a17142da85b9179231744a4803912922f345e5801d120e0dec50c84ed0c9e27bc1918216807308041ae80390ffe0422220c08d002a2f042e285b51792252448087d9013e0804483853112f21e7a154cbcb177a244453d885305520de427585510e890aa65e58bbd03fa00e42208887055213c204fc01d00ba2ef40468bc90002252440181fd013e00e440b888689c30b6c21344d9978a1f5c1e98855021e1ab2098cbbd04020d74024803909b204c213ac63b002a2f0401285b50b72171c14780b104e9136640b8108888300e402485530aa22ae2214c0b10efd045e08b845707850b8652482dc84eb2f1442c86ef067e0aca08bc37d06f60b843c840eb83c607f42eb8393040214441e140c38cbe0c9c0374025977a2efc22080c3004a026415f8ae0804b0174401802480a701140198126804b171c2dc85b50132014c01281e30b8a027c22b842901ba03aa04fc35d00ba08040fe80490251014e041809f0569009604c808d0b8a16d42458871084e10ac0708053019a02342458871180602642dc85c7004a045c083810904ea00e415a808307250096066809909b204bc012810889b304d42b04441811a287a21fc7d30725030e04680c31792290416e443792ee2efc5de835d177e24dc55d848b15c61a6a061c08d0b7210dc0618bc9128a2efc2b282d7091602c44c241e5978a2f244a28bbf177a1ab42b28547114e079432883cb008225ba21bc08d0b8a16d45e48bbd05ba292404c842688332f2404c842714921f1a046c015178216d42dc85c70c762f145e489c7168627744ef8b47177a02345df84190ee222ac5e386ff021e05ec07f81930a661e7220cc63b17922d1c4ee89df178a00545e087650d590e761be83790ae20b865858bca83eb0de4275408d977e00545e08bc3011a2f2c5858bc9128a18ec5e28b4713ba277c3b28bbd138e2f1c04c8b35168617142da85c70c6218d40fa801517822f2c31d8bc5168e2f244ee89df0eca16e42e380fd0f62245c0c9866683eb0b84193810f10ee05ec2b8837d084e2b541e18a4906ba08941c9834703e90b8600a8bc10c762f145a38bc913ba277c3b286ac811b18ec5e2801517822f244ee89df0eca29dc31d8bc5002a2f045a38bc913ba277c3b28bbd138e2f1c04c85c50b6a171c3188635011a2efc1708bbd138e2f1c5e1817709c20d1c1e18393044a013c44e42e18a8e0a32046cbbf17922ef42da8375011a2a7c5e48945011a0b845e1808d02ee05ec5df863b178a00545e08b47179227744ef8765177a271c5e38099128a17142da86310c6a139c2138ad5078629241ae8393044a0d1c0fa42e198ba18ec5e4801517822d1c5e18bc513ba277c3b28bbd138e2f1c04c8bbf02ee0d1c0b885c703c617142da802906f213cc1e18393009e027421382e1179229245df8bc309b20f0c327804f0d46122c4f14375938e2f1c1bd8ad485c30c9c1484029977e200c01441f597862efc0278b0b041e04bc0c980ed122e01dc34b89ad12d902765e2868114e60cfc097408d8b8e2f244e38bc70c762f1400a8bc1168e27744ef8765177a02642da8547051900c65df8a8709e213ac071837906ba00a60fe8055025d00562da85c7005202745e58179002a2f1c0188bbc802b00a404e8bcb0b6a171c1ba8029013a206c62e8bcb0af21bcc07180150b6a171c5de8a870126080404681b3002a01741ce809d179607d44a8882c83eb) (ReplayFast.packedGroup 6 0x8c21d9c61b08910e764f98bbe871b236c5df4389979a186c28343638b962d8c437889a86470eac2f9431984da118c3558bc6841f13c410781f085bf249c5e242bf871e06241ae42af979629fc5b1875e85532f445e78a750cb22f3425684ba810329fc475407f810201fa153c85517890a4e5588bd0851f29d45e84279978a1d9442a4277978e0264213842b10ee0384031427591562642139cbcb0bfa2f2c1bc8aee84572f3428d8c1f0a2d08962be886681230244124828c80d301d403482ae84430dec5104217893e08042d0837b0631085642c8b630d09083e42887aa841b04cc37342098a4603a47ea8f7d13ed07d6125892b0525079603a80690571078e2948c8505f902e65858bc1179e06cc05c4185849a21642d541658fd6240a098cbc510b203f442a41178e5a2f42087cb6115b9023e04786d482133ddc38c87f70e421ca415286f90c4e03de8008ff10166237c075c45d1f15030e3d3838c817f005c00883550c26111a05cc5270acd02d624586a2815b28943388902814f06ec3f38bc4813f15fc2c38874812f094c2f68876811b24041df4039873224942254015977e04e4241812a800f2efc31d80151782001c5e1808d0b8a16d42e38bc905ba21b45248097178e029c04b8bc70c7600545e08007178621b404682dd178a1f5c2e285b50b72171c5e48b4510c6218401c80b502f6241c29780b10a660a3c0618bbd04f2027c0ff40a78ee219dc19f8bbd064e1bfc52e86510856109c070854f0aca00cc24589e2813f0af404f854e812f2f240468a4105b901b6430836280bb2f1442c86ee806f06240e14031836a0baa003c08d000e04c45e34025891629842264007977a001c2e381e2800f0174003808d177a16e42e383470cce02c4104876f09161592003c08d02622ef462e863b0c6a18c42dc85b50b8a00540468037004a001c5988b4500da2f2c5e48031128a025c2c180eb03fa200c1a382db00aa10ac22c89ca812f023431d8bc9128a317431a86310b7216d42e28015006e00940038b45166200c40368097179602b416d84270eee03141a380a6815b2f244a28c5d0c6a18c431d85b90b6a171400a8bc1011a00dc0128007168a2cc4018806d012e2f2c0568bc9128a0b5a056c0ad05b6188421580eb0ae6115422c81fd100601544f340ad968a023400a8bc10b8a16d42e3863b178a2f24318863505b610ac2138777044a0de41098803014e02b419f808315421a02056c5c50b6a16e42e38ae303c601740fe85d704020e4c288842e812f2f2c5e48a7d06f22624213406d978200c453f8bcd068e01b453e81bd178a1ab445a877116162f24018894501d60b6c213879b06fa079457e867e80db162c2b28bc914c2025c1c48213009e061c4be403181322ef2012c0c1002a2f04012863b178a171c2da817b0f6201b463c87a7017202342e28bc9015a000401881bd0d5a2ef443183d30832136c3b1869706fa25fc4b74031804a02b42da817b002a2f043d885c712220a3c04685c50b722f2462e803105ba29fc297879b0c9e2f0c1a3808d0b8a16d43188635009e02fa060c099177902b62da808d0b8a18c431a8a7d006207f402a8a7d068e29fc5e684a5012f2f2416e82250a5d009605c817b006e02342e285b50b722f2462e8bcb0212009404c8bbc804b00940758bca804b07f402a8a6115c62ef44018347015a04bc1bd835d018215242788097041e009415340c1868e029a05cc08d0ac902765e682010b422a5201bc08d09161592018c08d0062122c2b24031979225142da803902f602d42e38015178200c43d88911051e02342e285b90c6218d401b804f05ba0b5c297890715c60ecc11282de806f00c40468347002a2f0405a80390f6205ec2e385b50b8a18c431a8911017d00c662e85b5007205ec0848bcb016a023400a8bc10b8a16e42e3863b178a18c431a8bbd1542030443087dd0f4a29cc340827312220cfc05c810f18ba16d401c817b0212171c31d8bc5177a00545e080c10f4a02d455088610fba1a0419f8a2f14e62f2c02a809d006203dc01b410f83fa0de4275810f0aa210da01bc551006d030604685b5179602d42e280eb03fa08142da80b5011a2ef42e28a1f01820592075cbc9128a0de450f84e081832f244a280b5011a17142da80c117960dec02a8011011a2ef405a803902f616d4318863518ba089416e834703ea227427840c18a5e1a9205ac099177902b602e85c50b6a16e42e38c5d09d613b42a88549154603aa053c80303fa0154106406d864e1bfc1464047830a085405a874a80732efc003cbbd0132001a012c0b706b9001e023863b002a2f045e2885901fa171c2da8025177a2a840368bcb007202342e28c5d09ba04c4003863b178a00545e0808d00722f0c098804710b212542e385b5004a2ef4550806d17961714318863518ba02e4053808d0aca122c1a385c50b6a0dec1bc835d015a013c02e85ac814f13ac2a48117021e08ac056400782ca0dec1bc821706f202345e1863b178a216424a83470b8a16d45e486310c6a15242b982dd0a5e029c136822500aa04dc0608006842f13c416e81f58b8a16d45e4852f17860d1c2e386310c6a029c0f1822500ba01541078029012e0d720b2c645084d04c65e48a4105b902e605c80b5011609dc27840ad9792080403a852f05b9011e31d8bc50b8e)) (q (ReplayFast.packedGroup 6 0x5060a08142836b06d4320450f8a1e2f3a2e9c5d317a10c264a283088eef1f5c46588a711451d0e54687d28af7274c3bb435381620d4a1fcc9d307f105562bd8154810302045e8465f8e862f42087c10f17a116d6193865e842b08545e8420d841a2ef21a2c3450b691a1e5b886868b8b26c45e840f181e22f2a192c14d0b8908961928224906b22645e645f3829217ca325c64b17a10e9e5e8861304c610041d3480b874e2f42344c689179105c60078170894b250c252428795762f1a056ce73125e1bf414487f5015a0a1a3fcc7b10ea624345b98ab4811b25244e8808c850f1fe4143464d978222ac326475f8e061d7a143c287101628a2418ca29050d1d7e3af82869017391423c48079c960b0c382480584e21bf23ffca79177d1b9e72582c30dcd1fe60058e450e051fd65df8d7902760702355c6ab0c362aca029c053131607a23f5c9c717911f9e49a8bc0820f2ef439881068fa71efc44c47c58f7e0e023e1c0e309e1095e04c85ed04ae226a3ddc0991135115e22b8bc68d7305d41ae445788ae1ae23d5cbc1179609cc40681fc841f1eac10746158dc623ea229c02308a5016e5df805b0c291ed65df80b1067627ec0e147ab81c613aa3d4cbbf04020d7402481288f4f092c3e14601879613dc4d044af979612bc3d48abf0d1d0d6e4e3835a86a32f441a886008f4b2ef4010801f06ba22223d1cbc707ea2b4a3d0cf690fc105de0bb854f117915867aa8bc70dc615823cfc6551e2e3c0c4348f231e721c447b48f0b1e3e288c4f642af97962d8c53f82af0406322c456457b800e15ea3cdc1a30339017e4a289dd0949010e021805f02511e4e463879191ea2f42358c5ed074e001c25985d88cb718ec56745e19446178439d865a86d70dac1b98b1f0d621d823c7c4b30c761e3a287c66f0a1d1dae5e88aab194a1daa3c7c2530d6916a604c85a88a8f2f040a5814716161a5c2a346b587ea1ad23c6c70b1e0621a2229c01d0716114a3bfc5e908c5169e30885a68e9f287c5e34009869600221fcc3f9138e1d3c4de477787f2271c227845b178d1dbe5e18dfd0ce21d123afc47914510e9e2e48c5d074d161e2bf858717b51d76245876e8e9f115c5e3470d8152019c1594047808e2f0a25ec61f0f81063625e818c8e171c2c386873b1e45177e24380b1072202fa175c92f0bbd06960d282ea88a3037407084508e8b381c512444b81ba112a1e1cbc704da0f0a3a1ca7f1275168e2fe8a7a874308d41d0865306c207f45e0817b0b451cf65b1861b179a29fc355472f8b7a07ba377c09b0f450cb6196833d17b50ea64898bca8287050c49583a8848309044208bc08dd309ac1e546e79cae39aa226cf170caa251a217cbd104be10ba03acbc9137e124a033c06700ea1132372c985178d1b7e7088e13108a212c5ee419f96c2067a36dc59d07cd174671b82c30ba119fe78188690cfd126e6ff8bc3178237ac24d467f9faa3c5c32a8f230e1e19fa36ac43317ba2d545a94485890a2f6a35ac60f117511ce2398bd08d6729b45e846ab8c3e184c342469d9792137c2a1469b977a033c5df442f97a21844217468b97a2218449d46898d46327435246818f62201a320c3350586190233fcf3911cd126e3e8849a8b63187c2d8466d9516247c3c9456d8b1a15b2333c0990d19197e45586ff0d190606460820e82d705ac0c04659978222ac3fa465781622efa168ce131c22397c73082d1111a104a326c7b10a8d0c561a081c9019e0c54182413193ba277c5e287650261192e4e387568a3f2f342bf851f04550ebe5de8bc10032007401f83af12b5089623b8224887314540768259804210e20b8c171002e09642f488c088a70fd41c984528c8f0cfc16c4623979209bc50f44738c1e11ca310c9c71791183634b8aca8c0b2f4453f885e8be7051c26d82fe8bdf03e407984248a7f14fc43a45d7862a1932225c45708950ff61fe8bd08ba70db449d429590ee0a5204bc099012d171e1fa86588b8b2f444e68ac487fb1cb45b183fc81db145407645b9809e04ba261c951098503c658580f08b6b1224336443f887e10aa2d6c6cd1fcd168e5e583790b4516ae5e889c7158916562e585b50d09160e520896a81472f3424f80a28ae32efc19d89da81ef3d747bb87190fee1c8407b86de855b284c15640f181e22f2a285c50b1065158622e8f868607093442c851a85ff1f7c3b14221978a0bfc615830281db2f2c10085a10441039607280ed084d156e5e884a70c761b922a4c1930f7e26bc5e14065977e184c05883470b7e049c03282008a8f2f043b2868a8a5f092c2f7452b979615e428a4439977a0d7421c82008a53184c3aa852387562f4228dc31f0f89145e302860c82eb2f040ba821b0d2914465e683970dd1141e1308263077113be41a84ef178113f65768bc889cf136c5e444e18c921e3c09242e585ca3844144829b1bd637a46168e12869f0d3c5e344d992be2f42184c9c3106106d618481b48977271c56a4031861200c21abc35717a10e8e1d18bc2894b2a0434e408d95020232232c957179d0a161428bc288c72a3c5e844418fc6202a21bc78d178d10be5e884650b990ff65e88685193e19620f1c1e31789023e1fe808e80db1f8c0364429812a2b82123c4ab048d10661248a5482cb0eec3fc40ad815a05921e3c01d003208c21dfc023003e) (ReplayFast.packedGroup 6 0x12965df84a50b123f9c7eb8bcb0b1a2ef45df9033026a04cc506879501662f34739829b0ede1f4c5e288ab1c6e11e45148e3f178619c46fe82eb1136132c78688671e0620a43168f5d0e223ddc09e8f690c8e1bd47b886c70fdd1296243812889473f5c7a9900905361dbc3e988ab1c6e11e4514875f1c7e2f0c3388dfd05d6226c38584cb1e1a219c02d90331e2e3c7c4348f030eb220a47af82990dc63ddc7c6871906860c4c05986dd1fb63e4c46844999ed2191c7ba86c70e3219a47c583128927198c7b48f70827b0c242e940c39f2629245e8903311f20eb47af813d1ed23ddc075834311a2117438983490342030c32244238a4a266a07bc53f01ee13cc2118f54891f2f4432388b888f7026440e44698f262f2207bcf030c5a20a443480f680272f3c009800f036e143a159c33f05651186455883c889f2efc06687a882eb2f042bc817482cf122c53081670b7d10f624585c0885325442458692883b0d244c1864287d33c2c42943e5977a2efc09d8d631af239cc5e086711bd2392c314423384662f221c2c449189a113a1a2c579037e15a2155cbc111560aaa19ecf0d0c59053e0a78bbc85b315e4379414f829e2a2c39f8bc8829f0b645e4814f02962f1c32283f5029a150c1be84a50e6e2f2a16cc9dd17910b1e2de89c70b990a6630a8560850f0fdc4c3425d8c320d1211bc58b0a39073e480872a837b275c15b40a7837a073c5e080a7178507ae5e0857910a104f67b487e880b7276402d847a823b18ac3b78dea82130e5c30d8487131d03263388a650c7d02fe316882910d23d7405f40c19bfa217205fcfe902121342031ca5f10d2016e39d8f1e806b2efc05880348087010c02d8bc711e62f2452082dc80b7010c17982ed124602fc02d80af1065016e0048bc900c6010c31d8c2b05c60bcc5df80b105da248c16c805101821dac255816b0726123c5e8813d1792010c31d8c2b05e62efc24380b11246018c255816b17a200245de85710716016c1fc85ba80b7010c61582f3095605ac4918bbf016218ec5e882ed17920b8c03180c100b62f0c3eb8bbd0ae20dec2478137002a00242da86330c720dd4302821d019205ec03c87e70f82210430588750fe2160429c83e881930474305873d0191047608e82b2827b2f042bc816f03d62ef45df80b10ae204f407c80f306f6211c2dd413d977e02c42b8837b0bdd047627584ed023a1fc2064c7f109d5030634680c080c7010c1768923017e23bc31d8bd105e60b8c42c86d103fa199c5de404392462f24004804300c6093412d8c3704ba097c3b58bc7106602fe5df805705b1018e5e489230086018c05f81d1177e19e45de40bf8b8a216400480c90ed62f1c057883280c72ef4008800d159e2efa021c923048a2ef418680bf178e23bc2fe80af0132168c2d4884f0cca1a3418282bb0772142c19e849900861604031839310020dec21e40c9894e184c4f040bf8b8a2f244e38a4105b902be05783f7046d01363fb87970f2a3da453880b28087074c0264009979a127c30d80c917a200244a88507179210745e38a41112a2efa004c009090e2efa004cbcd072e127c44c80090b4216240218bbf179a0e5c2c4849f01922f4428880b1027a128c14380be827b200c5de4043977e010c02883e481932f341cb861b177e121c05880a99792251441682d70dc9024e12f815480132ef40048bcd12a22efc5e480c9178e290444a4009801204f45de4009977e2f34049861b01522f2424383970b12002431a8bd10af6116c5e38bc914820b72049cbcd0b120e5c24f83850a3e024c14c845b08c211a43f8856f0c622f1c5e48a4117922f1c5e889c705b90a665df88c5177904f64628bbe81932efc099848701522f342c4849f0a22186c40788ef0852200c14c812a81272efc054813d058e024c5df8bc908b62f1c064879314820b72064c45b178e2f2424380a9179a0e5c30d8447137e124a049c0c901262ef2239c7eb0f2611ca2e2cbd1049617122dccbbf026a16e23dec0b10f1230c441c42e7849a0cfc173462b8c5628943de891d05d513467a98bc71fd213422e4c5cb16c6172244dca470586263241bca25104e09c2321c33113ea20da219c64308661a12114c739040208a43f34899979a162411545a787ea1ac2130c2610b4d22465e08b0b11211e36514878c912b1a943448793132922363e98478885f2f4431d842e891b12345df46b18c22092c358448d9792223453f8bd1095a183c24684ad14fe2a0c446889517a2183c44d8bc1128a2f1c44c8194913b0bac31f489b8a66188c2468bc6913329842458bcf14fe2f445418bc70c4608145de86d70162219442d40098912002244ac88d0f122f0a448c6970c99223653f824b17a122265e48a6113aa1a4a443c48b0ac922162c582189107392c16188819ca60be243fc9c717a217a4560427184e228943de891d14c921764028e070f7a1dbc6f58a648ebf1c043af48318c5e1f4c381847910610e8642e83a08dab29fc36a41c1900a0702434cf3b12991c4679d899e88f73cec38842e985d211ea385c8dd0e15219e46e8f2490ab21a4385485390d23c92172c2e51c851fe61728e4480170b9400542898512390a3e9c2891c8918be144800a89df13bc31746fd89de3902315c92f0c55190649786fc84e309c43154295852a2f1a0a1cb0b0ff1))))) (q (q (q (ReplayFast.packedGroup 6 0x292019c77f17a100065e08001007e2ef2017c943039d00060298bc700662f240008bd1179e2f040228059007608e411e8bbf128a048c017868914922ef404c8650805f2f445df8bc102d202c422c8455024e0d2c136859b0bc618c442883a70b9e00bc2ce4053979200045e88bcf00322f0400e80450e722f0c02c823f007608f45df8945024601d4520819502d20b740588613138a272447481270cc22f141a5876d05ce0b4c4058193063a0ad407d81a0800300044a28bc880030b5c5e08bcf000221440f58fd5179615f48048019003a011439c8bc300b208fc01d8239047a35e45df80b111d2049c5e28e73067e0d2c0298a7f179220b402f8bc700c21f9435b835e80c32ef45e280b107a60bf43b687e313be0c8c3228a310ca221bc1494053816205145e68fe90c3637ac14d862f04e21f4c38183c700322f0400e87391bfa299450482271e061c24514885500b2018411c823d17923e4c41680a9178e0e5c518877520661b3447a8989093a358c29680310f3d00065e78045178208e411e8033177e00bc0eb81bb014e0b5c0588053067e0d2c0f1809103762f1405382fd0032007439c8bc3047e0d7c35b800081232f340df80b1036e0a1c56f86cd036609b42fd8090837f20b45e3400187a62f3c00081b710062ef20d0c27f0ca101165e081f303d230945e74033978200cc02281f303d230945e7404580760164094403380660114094413d978207f40d9880c824b15e45e740279796009c0928bc704960552097ce4b05861512092cbcb004e129c43f8a4105b903de415886881d70b0c45f40c38ce228247398e4b017f394c02dc2c3131901365308870804f074c01380a70d5a08145e881d3178a0f4c4ee8027014e2efc017802b0d920cfc026848b0ac901360588124804f074c5e28bd1005e009c102804d07a6277414c8bc71482133a026c1d31ce606fc6f4829b178207343b787d3178a22ac71b847914521d7c71f8bc30ce237f46b182eb11361c2c5de832717a240cc017802b004e08140538bbf09963c34433805b01ee0b2402680bf01862f444e98a61027a2f1c18485aa81873da40618bd1177e04ec6bc90331ce6271c5b0810f064a1d5c804867b095a2f347f4861f11720cfc4f58e4b025e0624161829d026a080442488690a6a3e4c1c787151eea082411540c3978e1bfc22e8a531e06296438989450c5a3d7438887e11f2640247bb80eb01860d0c46883490342017c24742998dfe294c52487c6827b04f45de40bf97a23d544e38a1e809b02fc7eb8bcb004e00bc0df8bc103a62f144558bd1039a2f0c7398de905361dbc3e98e3708f228a43af8e3f0ce237f4175889b0e16132c786886700b640cc0268bc71eaa1bfc7ae8a530caa292452f8f93079a3ddc7b487a10e321bd446887f706863f6c05990090fd904f637f887114a502fe0e98e73178a06fc5e088ab1c6e07346f4829b0ede38fc5e186711bfa0bac44d84cb1e1a2962026c205004e00bc0df8bc103a62f440e680a7053202fc78b8f53009a271c07b8de90056402409e814d891624da09ecbcb177a04f45e88bbf05d2174c0a688b90162295a174cbc517a22f0c5df8bbd025204d44e3828f16ae2c7c73988ab1c6e0a6c3b78e3f0ce237f46b182eb11361f4c23c8a2909963c344338f1f10d23f5c5e5875f0e16016c09d8d79114e22d48198f6901623dd40928719067e0e0c36387850cd2288c7c58e4b1eba0c4c161865d094104f65e6849f02790a664e386ff14a6251416d404d83a62f140df8bc111560b0c7eb8bcb1ce637a414d81cd0ede1f4c71b847914521d7c71f8bc30ce237f46b182eb11361c2c2658f0d10ce016c5de8bbf027635e40178027128a154c8048f030caa18b42f087111c960ba47af8f770e320a6437f85fd08c2134c7fc80b10caa29045e889c7064e40cc37f840d14a63e4c1e68415102e16b4026429983a639cc5e281bf178222ac71b81cd1bd20a6c3b78e3f178619c46fe82eb1136132c7868f030c5a1f4c23c8a2910ce1784388875f0e16016c7a980bf20123f5c81985531e061d642f08f5f05321b8c7bb8f8d0e320c4c1a180b30dba3f6c7c988d085932ef40998a92827b2f345e58bbf025204d409985a1079208ac06e835d0312186c28c40bf978e3d4c7eb8bcb03a639cc0df8de905362f040e6876f0fa62f144558e3708f228a43af8e3f178619c46fe8d6305d6226c38580a709963c34433805b177a2efc09d8d79206600bc01588cd14be04f47b48647090e3dd480480bf163e0b2409486c7026a392c29d849905863e2c14e8a231eba3dc47c3834301661fb47ed8f9311a102fe7a98fd717962f341f78f031f2602fa09ecbd1178e29041e640f783a639cc0df8de905362f040e6876f0fa62f144558e3708f228a43af8e3f178619c46fe82eb11361c2c05384cb1e1a219c02d8bbf177a00bc01580270022003c102858d0ab2152c2ae9009027a2f445df8bbd064e40cc37f86ed0f4a294c7818137149211dc414862d0e22251407b80c30b1216042c78bcd091e29fc32f89dd0fb21a0c40b83990c3e09b4058844881ef3e4c09a8bcb1fae17f450683df1fae2f2c7c984770b1216042c78fe701ed0f7e1d68a0108463f9a09ecbc71ea604f45e88bc7021e2a243118bc6827b3f5c2518589179a129446683df14be04a409a813d0931) (q (ReplayFast.packedGroup 6 0x5144e38a4105b905160128bcb0ab62f3a098c0250ab62f3a055c48b07d50096012815d177d01a60058806804b2f240348bbf179a02ac012885901fa1cf453f8b6300be051413c86eb02a6251401280b1068e2ef409886930eba059c027852e828b04c430240ab831a11747b48bbd1532195478b8e731e0635e4402862f004a081c41b87d30e060f843878bcd177e02ac7aa847d0e263f5c7c987f7036240cc034900902763f9c6b18e4b111a28a40778f751f16237c32188d10fc21134785814504ea37fa0c6c18d178d081e6bc88050fea358a0d8cbcf004a2f2c00384a707cd02ae4e38a4105b901a65e48069004a08245e340699fce2f34055854108ba3da45de8a991e2e39cc6bc88051bd609c43e98bc10fa200944da8a09044e28a478183d50c5e1c0c19088550caa276438980691faa08247aa80ef1eea3e2c18987211f26237c0598ff1200202fc785844d0fc223447ed8fed1ffa185c1f682a50886402425c4069979a2ef45e78bc11f2611746bc88051bd609c43e987d1136a2824113862f0e0639cc514832115323c5c7f38f691e0619540c6885507aa27647aa80690e2603bc8198f75017e3e2c78588df089a402420e40ab83622f3c5de80ab177d06c65e38bc9031b251401289c714821a92055cbcb178206c44068247013209cc3d58287100602aa034cbc1177e12c4047806881df3c0c78b865514c50096012815d177d03966b18ada804b2f445e68025179e03bc0728bd10c262f3c25383b081df24540488bc681cb2f445e78bcd004a03bc0728bc7179e02445e840ef922a02445e340e5979e2f244a28bbd14822efc0588bd11792317426c887f019a286433940d99e161132012cbcf17a2009406c8bc707ea1ac206ccbd1179e0094259860f17822ef45df8347016203940c680d881cb2f441258ac7050204b2034cbbf068e01a206ccbc908021e4c13f4025979e2f440128091178d01a65e383f5177e2f040d8857902ea179c22b86b900520de43d187cf043e16e407780e4804b40245e68025179615047ea8bbd153239cc6f5829b1af209c44468a2910623e4c7f38bc10fa240d478188550f3e02fc4da4025979e2f040d88bbd02ea2f442538bc9128a29045df80b1068e184c42b8195024602d43ae8167004a111c0e1804f1006080406c8069040e119214ec74102a9073e5e58b0b0fba1f7c3fd415d868e1ef20a2c6411c0e05742f281cf02890a6652480b48527122c0ca40db81b607f213fc93709161d7402a885a847f3c5c53581cc808f011c1c940398072265a0d6c373133a122c519415388d2171a073c15102a61662072c42501ca039c3bc406580ca06b45e78bd110b21252111cbcd154e127c26a86c0839b195452f41ad839a2f040328bd1177a2f2442c88ab0e9a1ec439e8bbf035a02c45e6860513ba277c4488765122e064c15641cd977a2a646b186410c5e2f240328bd104462f3430289dd13be07346ff8e0702ba1f4c381888d0f26216419b8f6902c62f1c22e8f551e2e1f447c99033177a19245df85c115b60d1c245815b0cea0c848048f030cfe19544a2885507aa11f452f87131eea3e2c46f834910d623443d08a231e3e3c2c05f8e730622248c04c8a3f0d4608f652483fa844701945e48bbd035b2f3c5e88b6310b219245df85c10746209440f86b70ca60eac21482a882ff2f245e88bc70dd6271c41785aa82c72f445e489c7143d0196125806482bb2a6c3154143978e3d5422e815c822b29143434065979e08f4032817f02c62f244868a41128a25c2032cbc9047a2dcc1118bcd177a1d1c11f80650dd6045411e8bbd0c92050c253835b126e10f20a1cd630c8218bc11e8223179a1d1c5de823f00ca1bac0e68dff1c0e1f4451287d30e06402432a85411fce19247ea89151bd60bac50482271f262efc6bc8a990b8204ec0d68f170916056c7398937064200c43f5870f206a1e7a08acbc1112224543ad84a702860d6c3c340658e8e19240aa83f5122a2f040d88bbf0b82122c49b87eb13920d6c23f81cd097e130403281150aae133211fcabb047b088c5e68bbd178e08f45e088ab16161ec42a383f50c2605542e483a906fa105c3ff847b09ba191211ecbc7047a05547ea845d1ed21f447c98bc91eaa088c5e685411fce358c3208bbd0c9219544a28a991e2e2efc6bc87f50b8204ec0d68a25091639cc3e9809100be137c0568693039a1c3c0988dff201211f46f5871300621bf43fb82270e4228a45358a5f1eea3e2c46f80b31fe2400431383ed060e110c25c8ffd1fda3f6c46887a114463c7c7818f0a847b2f241118bcd02d202445e3423991562c2c3404223979e18445e48bbd0c9212cc11184b307cd088e5e382c7126e122c2e0421b97920eac35242159e3e049a104cbc9128a20b20f9ca4700b507a62f08f5c83cb381c41b41e18c92206411184cc83af21645e840bf9c9602fa0e7c6fd104e28220e6c6b713e106fe24587ca83431a6c182416990b20cda0adca091105055e0f089ce828b394c02d412794461c4207bca6b01ed018e7858062817f282405f40fb9412291a06ece3f1101018e4338062814f122c34940a597a229fc10a40758886402425c40658436087c5df807500c9024612589b280eb122424185dc80c3054c0ab815b055d016606e80e10709014e0f288c4808b09ec15c403b8032) (ReplayFast.packedGroup 6 0xf642b542ed8112394a05dc0bb06e10ba60cd82d10c510b9e7b4845d05e10b8e2a08bca85330a647ea42d988ba24f2169ca0b08562a4421340a59bd6022471b80a50935081e00c820683033dc432a8a0481e70e2c1fc40e39796129c5e080f31036038c2bc81790bd2094c0dd830b03010b3e46988cb0bd50abe2058bd0837b37f41578bc280430cec122801f0042233c60f81bc857313ec28184f0856b0b0c17c42af978237a4338889c8097012c7ae41cf9fba073a0f9c73303f9029602d81f310220292154c0b30e4a15047f4429987de236208ec64102390926124820084ff2f444ee86ce84f31fe423c427584e235e2136cf5301dd09761bd887284b3061c1524249871e0f02123cbc704da2004216423d88d6099c2f5421f843e18aa11cc46f08e22f6a111c0251576088a114c01f04b1088e1118bc9004a29844e989450d25088e5e78091178d087e4138744843305dc15240e79ee2039c502406b84e2209c03541ed8812101c0f64213830e0c1a104c72501660fbc7f341c99fb607220f8cf170caa1c3a0f0cf870655076e1988722839f0cc47f940b381661c8a0e4c0b31fe507067bb8f8c83633dd438b41af9eea3e320d6c7010e0906ae31787028017002c38141a7a0661ca20c6d0330df5061e81986f8830740d4394417fa06a1bea0bbd0350df105d634981db0d4905ae2198bd082c710fc5e341458f7206b201cc431007104c600d8176823f0d145e740f385b22f2a078c47b178d036e0a3889081b318cc18a40a18c660282048c09117a102be12480ae81ab15a45e740a5811213ba04ec7431799022631586fc80ff02240fe406b83822892032c47d0e29012e78180d8808f2c0c35f4029800e0292012cbc9179e019401484b317a221643a889dd008e277c3b284ad07362f1c5df849f17962d8c30e88f50ffa12dc01284b501aa0d045de85b90f6222ac2c581c901e22c2c482890900962f3c0328029096e009425a8bbf01aa0d044a284b317a221643a889dd13be23d4256839b178e127c5e58b630c3a2ef402387b106221e0c0d8811f0a66208c3ce404b8a8e060c3f389170486064c40982290425011e0128bc1177a0c445e78065005212dc25a8bbf01aa0d042dc84b317a221642568bc907362f1c24f8bcb16c618743a888f50ffa162c4a281b10402061c10c805504222392014cbc9026200a45e389c70e9d00a65de8029179e00940e4809c805301ac0988859179a01942568bcf004a18ec17682f305ee2f245de802917962d8c3d88099014a18140a986d313be27743b2861f177e16e405884bd13f601fc0c98393122e1b2c10280da80532f3c0128bc900d62ef4032855f179a04c404381c905ee19bc0258205095612a442c863b0ed6155417982ed177e00a41ce80550916228407c80f31792251426f871f0c4a0fec21a804680d72f240988bcd179e00940328bc1177a021c0a28bcb177e033c0358940828b2efc067833917820c440e48c55095212ac3378029035e0e740dc86b9085213241ba413197a22ef40128065179e12fc260859f18ba0ce40e4871c80cb2f3c01281c900ca2ef404ec679177d02564cc8c99133901960328bcd004a0bcc3c48bbe80cb2f3c0128bc9012a045431d8bd116c6216403281c9014a181453f8b7516f6277c4ee809d0f622c2c0e7868f095e2b9455b8abd03fe136c3c1889105fe1a5c11c81e1034e164c300409d977a02545e0806b804a0bdc5e7863b17a2181447a82ed179221643b58bc705e602944a2861f05c62efc3da81b10b7202c44998a3f016a0804524844b11e101960328bc702c601ac0328131178e2f3c012809d179a0724261882c82632f3c2ad8024813b00945e7809500ca2f1c5de81310c421ffc302406b80ca009404a8bcf0c762f4442c817e80cb02545e780250392024c5e8885916c601ac3558223179202540128bcf012618140528bd113be277404e8765004a2f3c02180950f6201ac4a2809317a229fc5b1885916160194012806b12462502032c8910c9a245c0328acd15a22afc4ce895d156902760128bcf01262f4442c806b128a02545b18a7f02a61aac0218bbd03922f040ba8579062215b43e7839300ca00e40588bbe80d7009419c82f3013a2f3c0128bc901262f4404a860513ba277c0528b6310b21aac319863905e60b8c5de806b0f621d940a28bcf004a2f240498bd10c0a02644a2892311ea0bcc42c876b16c61aac1718bbf0f6a02c44998a3f047a02d20a2c891122e064c25e8bbe80d725140498bd111ea021c49181c9178205d43e7857903560e4c0d8820106f60dd426b84e50be206e40f881fd00d60e1c22f80f5076d02765e686370cad02565e48095031a2f1a04acbbd012a02720a0c59104b902862bb85f708ee175a04ec025179e2efc0e48678812b051404e88f5177a2f3c5e58bbf004a0ce449185b90162005431c8633012a024c42c876b05e60b8c4a281b1014217f422b40a182ee080204ecbcb004a2f3c0a28859177e2ef419c89230b7202c400a86390c6602541798087039216ec04e80251796248c5df8bcf0c6618e419c80b1002a15cc443838d026e21d429f826d0c16050204ec887177e2f2c1ce838d013a0d74050816b0f6502765e5837b0a7a13ca04acbcd0712186c0c8809d0b0a025422d82ce840f013c44241b1977e27a414c820c831b))) (q (q (ReplayFast.packedGroup 6 0x24345b9825f0c76036c5e48a41076e2f0c5df89b917820aac48a8b0b033a2f3206dcbc9004a2f1c52080db17a2271c4a281ee81b700945e384fd179e18ec0128bc701b6097c5e48a41128a0f0c36c8bc1122a2f34259872f06cd039e3c9878681b72f3c0128bc70ab62f244a283c0816f3d4c5e38799035e039c29d4085979615e40bc820f03a9009601280851792274c530856481430c34122836f02620d72049c135026603b2043c11d1bfa2f0c2f282ec810b02445e74043979229844a28a41137e1a9a012cbc9076e37f45e18087042e02145e58fd701b6248c12d8bcf10b2024c0508043128a2c7c32b8bbf1af204ec19d80c1004a0c444f281bb02ea08d421a8a8d0f7e01b43f1817b03d606e434a866f07420a1c1e285f10b62046405b8393038600e424482e282eb0edc5e1821701b602145e5825b179e37f47eb8093008635e45df813b018200940dd89e5124609ac0ba87e50cd6010427a4175876e37f45e18217010a2f2c06d825b179e010c49180931fae35e45df813b018200941358deb05d606ec4f283110c820fcc0d58bc9128a195442c83b11eaa3c5c22e8f691e063e4c32283ab043616ec147856502ea29146b183af041a2d6453386df01122834384815b0e1e03bc55782f711be09647f3849f08710b8e32489ca84d72f245e18657163e251442c87d704d61dec3bb853311a60eac147888702ea2d6427083f117ba1ba43628b050e4e2b0c35f40258c820fcc0d58bc90caa21641d88f551e2e11747b48f031f262f046f4867105d60cac384815b074603bc55782f70fee237c17188d51ee228143ed80251ac5096e5e88093179d036e5df8221179d021610b808717920edc5e18bcf06a62f445b18a7f07da21641cf885f0e7a054c1d580db12961f9418881bb177e033c19d80b104b62c7c29986b70cd600e44c9814500820e4c4ae8963010a28e21f6cbcf04422efa12dcbbf019e121c1f6825b0f690fb643d839105890d4e5e7835313722efa1a9c3f5042e2f3c31d825f0c26172404983b717862f043d88b0b07520d4c21a83ed01b619644a9896504350fb65e7863b177e0c3438d435381222f3a10bc45d1ed23c0c7c98bc9076e37f45e18bcd1fd22f3c1fd84091e2e19544a2864107e606ac205840d177e35e4067833b0162030400a821708f21c24387882d1eaa358c557835315b60fb46f588df0ce20bdc0ad80ee842f2efc05880cf067600541db8d79081a102c5e68bcf07f610243208dfd07e606ac5e489450caa3c5c7f4845d1ed23c0c7c9882d1eaa11e4384870f155e104422e8bc9081225145e68bcf07f610344168f551ed2195478b8f030c820edc6fe83f3035611e4384870f155e102c7f48f93076e2f0c3388d7901822efc0678311179e186c6fe8d6313262b6c0ad80ef05ee237c12280211252085c29a840e882337ac6b1835382762f3c0dd83b717860b441ea83070fb600947088e13048a19e412083530c7218cc495440f9faa0962206c3b717862f347f48bcf07f610242058bc10c821dbc6fe8de905d60fcc338832b0caa3c5c78181ab0e121c3c5df813b1af22f244a2845d1ed23e4c6b1815b07aa089c01287db060e20b47aa440b979e1e3c5e64409979a04245df43fb97a212cc21743f99af203046fe8bc315b60bb21f9c35b1af10fb65e58fd707de0962176c2ed102227f21efc0cf17a218ec359809904a628420cec47303390f667b4845d13fd0f3e0608dfd17862f046f4867114ca27f212cc7f704b10f0e0678bbe838324f424981c086db0d341b6424781320f0c2fa8246876f0edc5df43c1938e2852171c38d03923f9c1f782e2876f2f3c111822087632f444e38aa8874f0fcc0fe43a38caa1c3a12cc35901660962183c45d1ed2049c17b88df06922814183439791be28141cb439b86623dc43cc87f711aa29bc109c1c904250c1e7b888d507190b8e0ed82598686063412c4213860e084c7f383ef05c50e3651b8725034e0e3415243979ee223541a483068427076c1094307946e1c940d38307071b061c14cc343068a0a643e64213834e0d0c10940bf80963dc40e088df069223540ed8a37017d0e2646f838786b20d0a14cc2991fad002e1af800a86eb0b9400543718ff2002a1afc21f0ff10d6e0f287f88697008c00d824b068e184c0588a9c839b0d040e642078dc60b6410342b58f320b6433182b483d30cf40f4430980963dc210cc3ef1fce1f3205fc34302fe0862012c2f51c9601ac05f81b51cea00946fe42d18c8201ac3e984791c960bd4176815b05a20be215acf55140903ee07d82b48007000c18487cc843f190410f811c83cb030440281e4868b400c54b418da00206320bfd00102fd0d0e8008a9686833c344334183a012060a0d3d009034d0cde80486f6836327640d8433188fa06c2113c9d90e2502260448226865728241134315864e0c343564229862a2f22098c0230261006600c822881b7052c06d41f1864207c2192c75f03e10c5653081a90d250b2e7088e1304760b2a108cbd116aa2ddc33e4189831227aa010c019004101ae035811c83e72f04108830b03e508567858214861311b446a42ff816221e436684f90a0210442078a2085ef3da422e8798808f0f2c02341439ed2050a179cbd105e61a0a103c45d14dd007600e8206825b02c430d812c85e7328c33d42f1879e) (ReplayFast.packedGroup 6 0x290437584db0d4901665e38a41004a0a9c4a486a4807703dc39d8a5e805b009c02c802700762f2c02b802c80b3177c30980b1090e015c1fa874108a6044a01dc025178a00ac0b48090805b23bc14e4027804a2f14111802b00b6009c016803b067e01647f380b11af2392c09d8e731ac60fe40d28025178a2f1c1118f931ea63f5c3098f690caa37f40348e73018209e451481f11e2e29ac11f81b10fee3e4c03040759bfa03245e1406180c20d6446f804b038101863928183054a05dc1a283430f9a3fe47fd8ad915ea01ec18488d480b32f1c4a2882c807700b45e5824b02a900e64a28a3d0c0500b60128bc5022a00ac2a0822317860e7c0138fe700b602c43098f69128a19546fe80691ce635e40608279145207c478b8e4b027600e4016824b02a900e65e38f530dd629043a381ff016a358c35b83f9034a29ac11f81b100722f1c4a2882c80733e4c091844707321c9c16780be805b00b40158541004a2f141118bc3073e009c7f3805b0162184c7b489450caa37f40348e731af2030413c8a2903e23c5c7258c83067e04ec7ea803b0056009c7f3805b0072024201dcbc71ea61bac5208b730e8e24540ff80b51bd6358c34883f9034a29ac11f81b100762f1c2cb80610de2040201dc0590c52384470983c7049600ec20980e71381016678b8a0702ea0c4c3908183054a05dc1a183591f26237a01ccf9308ba15040128bc504463da44a286551bfa01a47398d79018209e451481f11e2e392c09d882d1ac63d541fc8aaf034a1fdc11f872105ee237c1ac8343066e0a9403a8ffd0f9a0f645028f030fb500b60158541004a2f141118bc3004e3f9c02d8f69178222ac4c88091178e3d4c0cb40278056016c2d380390136009c04a8bcb00b215e45e38a410162251419f809f0f2614c43ae802d01aa25642e18402813f2f2c259803281370254015805b0b4e00e45e5833f016209842598355006502562d38bc7128a20b202cc02b00b6169c01c8bcb096602c43098025178a088c5e1833f178222ac4c88059019a00544f582af0bd220ec160863504fa0aec3f882b880b300945e2822317862f04455899100b100e65e38a41067e00945e28223178602c41308613163e2514641839f091a1bac4868b730e8e07fc10286910cd61adc1aa80370072122c2fc837306d61d4c4b187ae80b700945e28223178600ac58f894511960ef4530892510420fac4d389a900b602545e58abb178e092c0aa4095822a055c35d405b804a2f141118bc300560ef4324833f13c62aec22286b1178d00ae19f8bcd045602c4130802b132a015c1aa4059867e02c41308355006500ae11580b1179a12cc19f8259178e02545e5805b0af2026c31886350056033400a80591482251443f8a1880b300d443e812b026e028c2c3857f0bb60162015c259012a2f2c0158bcd067e02c413084b306aa00ca02cc3a50a120164227409b812a2f2c12c802b179a1844262405b84b202545e5802b1fae3d4c0128bc5044637f45e180691ce635e40608279145207c478b822b1ed20aac02d823f06623e4c1f287f7140e085c05b88de80572f1c19f8bcd045602c425980070fd605344f18037005600b406684970ace04ac2bb82c1013d025612c8bc7045602c45e684b3004a2f141118bc311a6232c19f8115121a047c7ea823d0c6218d404d80cd012a29044a2887f143102564f1803510fa04ac32481370146027c2c6857f04d20f2c04a8399070a21e43c983188137096404d811f1faa0cfc5e680b104c212cc1aa8032847b047c7ea825901362f3430884c4832f00945e282231bfa2f0c0348e731af2030413c8a2903e22f04155865900b61a7c11f804b0a760cc43cc8f7114de0d243908183054a05dc1a18a371f26235208fc259013600945e281151ea62f1c1118dfd178601a47398d79018209e451481f1045602c47b48bcd09663fa446988cb067e047c31886351f26065c520894501622f3450c8ac1050220ea0cbc9e3006e0124066887d025614d409b823d155e1fdc3908183054a05dc1a1835911be03bc3cc411f8456096404d8bc716e62434520894501622f342598611067e047c0068011019a096c3c984370f0e053427189e3006a21f40168201017209540cb425b84b2026c5e684b30c220a0a01bc33f01620984308835510b6098c0658036823f0cfc5e680b104c20d5a04dcbc716e624343758a41067e00945e2822317862f3411580b104c2251425980070fd6165c21b89bb013605344f1825b001a0814008802d0e5a02e412f811f0556065a12fc0b9178e2dcc4868a410f35096e0588a6884b3169c5e6422b979a2aec2d38bc6843721b45e84217979a3fa41f7820e841b0bdc106420f8e420d640c1820e82272efc24380b1067e0acc07f8a850e1a022c089420f868605dc152420d8fb605d201bcbbf01620cfc01b80fe80af015c0668646840f24ec444836c83df3c0c0f441eb8fb6195455780ef0f320e5a0eacbc71eaa28141034015816200520e1c3ab051d06be31d83010dae213a064cbc11bd203220ceca3507b1016e72583cf00b5060620085fe82eb3da47a98181035d04d62df8a1a82672efc6bc813b066904c60bb811986860d142a08fe90f99036e34f8974804b00945e384fd01b5028e5e685a1093e028c15f822a81b72f3c5e4894517a2156c0128bc71796)) (q (ReplayFast.packedGroup 6 0x37c3658bbe80cf091c31c8015178619c45e081bb0cf22efa030c22f02f601842fa8015178619c45e081bb0476384c7088241100218e433c8bbe80c310b41be86bd15d2210c06f86cb177d004600a8bc30ce22f045e3807b078e0efc1c9800d001e026401280210616384c708824101360a44215828d052a11d4524817b03ba004431c892a802300545e18671178206ec7098e11108a0904425806100f606ec012851b17962f4418582050022034c151806d099e0eac1e9809480c3018400a8bc30ce22f0403d81bb17a20c2c7098e11048201b416e89df09ce1a8c245801700f20c140678bbe80c3131c06280c70acd005e2288067046100360078bc70132009400a8bc30ce22f04185823b1c263844120825304ae17b428d806f179611dc23a8bcf0c76145c2ec8061001a005a030c4bf02c1003e5e383f5178e03845e38015178619c45e7800f00c10386143801517862f1c3388bc1013220545e48a49127d02565e88a7f048a0264012828f0e921a0c5ad829116f61b54132809481032f440408b5b14fe08445e483650ac9018604c802517820c2c5e582730bfa0184383813c812b16a4196892b0c720c12010c01517862f1c1228bcf0ce22f045de807b0376009418585a901ee02640708095177a00545e18bc700422f3c3388bc1179a219401e8286812b02545df40e1819e2efa010cbcd01c200845df40e1977a09140128015178619c45e0830b178e16a411d8e131c2209045e781bb01c2200431c80e681c300545e18e131c2209043388bc1178e2ef41228025061616a45e78bcd10ca01ec0dd8231013208ec0738639059608e421683770b3e2efc20c8a2b012901be5e385ed013203c421580e100de08c207bc67117820c2c7098e1104820b2c19686390341039e33c8bbe802b00545e740d993a62f42038c25d178d00565de82451c263844116807106722efc1e188a901b2050400a8bda81ab034404b40bd8902121203fc59f050e01fa04bcbbd002e2f1c5e48bcf177e094c31d865b0c2612fc1638a1e802f2f3c5df8221004a02f400b8041061a025c04c85ed179e2efc53c8bc3019e2f2406a89451616160c09185330f1e058c5e687c50c8903565e78bbf07be2f3c5df80110cb5005e5e78bbf004a035418680970132033c085835d0cb62f2452485ed0c76004400b84bf06ee0d4425d82dc81ab02641868bbf019e040a05ecbcf177e26e45e040a597962c2c1d486070f5a0d3a045c611125101e605e811b027e2f6a01ac2c31c9638dc40282890dce0292007c24f177e0cec0808bd114fe2efc19d8221019e03dc07386390c662f2406a808b0132093c11a830d00f2043404580e701ee00945df822100f22f4453f833b019e18e45e480d501320c3445881d1049e005c007823510c606a400a80b10e9612f43e082bb01f600d4447824f061a238c1b1817b0a8d00d633e88f5006a292435180b50eba230c32480f90ec62f042cd81f2806b093c5df833b0e96033c04c81d1006a09ec35085550d32259c0be86490509043600a874b097a1f0449589210d0a1654294826716b62d544718363006a253c0bd8bc114921a8c2a388a709ed04065e6818f0c7900d65df833b019e00941868277085610ec01a40fb97a229fc1d58645064619f43c0819e80f32f4453f8bbf06762f240128099049e08d41868193031601e40c78bc3045e14dc58f883505420a7c07d88631126144c32486b70eba189207dcbbf019e02645e8824f046a0c34147815313be0eac3da81a912ce02d40208a2681ef2f24045809917a2093c11a830d177e088419d889701f603dc0c58079178614dc3f281c281f72f340c7863c81ef225c5e88a7f049e08d425e87c10d0a14a41b187df1781039e0e88679177d037632a8a5e81b7137c3b240d580fa2f42045cbc700fa2f42041c08b010608ba064c08b01060a2a01bc037177902fe193830d0d5d02de1be8872814b09c406e40a3940a0f6204fc03f007a0e4c1d3409b804a093c3dd407f84a201fa04ac13908ea043203ecbc9128a0f0203dc63304490186127868c80b72c2c4d580da80b338dc4028289018211e46fe8bc3178237a43388a6501f5015e78b805680a318ac3c589fd1c6e014417540579e061c3c0f5403188ba3da4320806b0fa606ac1f0870f155e37ac17a808914520f5418387db014a00c4028cdfd006f00941118bc4805b2f2c7ea87d5041d00ae7ea8bcb1e2e08fc3cc88df0fb628147b888d503920aa40c181310549009e1a182190689004e5e78bbf004e00945e282231786004c3f187e504de29044a286a4804f2f1c01380070121009e0128bc5178e023c1118bc300261f5c5e087e30fca0c7c04880990db619144984013804a004c0f1400383823dc446f83590e4a060c15281770686000c1a2401382760cfc0158027005a004c0168bc7137e1d3a009c5df0c2602c42438057150a1d0401b805101fe0acc7f3808b026a10041aa859d00fa01e411a8613056604d43c98849067e2a147b4806100b215e400985b300b613c432782f1070901660128bc504462f0c30982b3026a1e4c19f8a850c92320c5e085f300b101867c98f53178e00947398bc5044637f46bc80c104f228a440288311c962f2c7ea85410dd6136c6b1882d07f206943858aaf0fee1c840c182a502ee0d0c1ac88df0f323c0c031405b978e) (ReplayFast.packedGroup 6 0x6fc0d286490fb60c1c7f382ff10f212341cc872702d505ee781845d1ed2067c0128e730caa00dc5e18f171bd6022451480ef0f32237c0188359078e08243e4849102f5067e0098bc8832f00dc5e18bc10282004c5e441939fae2f2c5e68fe907de060a0c7c085126d063610a818483173d545e3845d00c906264a280ba830f05042fe815881d7392c07540c78e62031a079c78b01e5025e24585c080df01bc04b40f3931a293473980050c7d038e1c580f30eaa2612027cbbd179627ac04c831f002e13a40c7837b06f2200c1ae80af009e2f4206bc2db00e1011630980e301ae0d540e2818b008a1a820c2cf171e060044106817f8fee05fa0c1c721030505fe390817e83070e1c08a4181824e1f6c5568f1682ff0e2408a417d839e076c0bdc3430229008604c802117a102860508bbc82570094009821a815b00940568bbc80c30184009876a822704ac089818c822b04ac08a81a682ef0b845e4403180622ef204fc09f1779024e0498bbc82eb00941534173835e2f1201ac2d10069001e253800709b105c62a68bbc82d32f241e08bd082c7184c3558bd082c3004c39e8bd0807300e45e44157856a0bda0aac0130c09054e009827e80f301e4345414f804a0b7a02ec02500ba2f4207ec02501f90506012886d17a104fe009837e827300940f1406180c22ef209bcbcb0af2024c41f413588f21d7c3c6412b82560a92098cdff178600dc71b82e4804b00945de412b830e001c0bb400f801e2f42040c08117a100b6003802c823f0b5c5e84003800e000a015c0070055046e1038bd0822b001c0c14113800e05fa079c0f317a100a60148bd08123001c0484033800e00ca017c02f17a102a60548bd0821b1f145e8410b86062f4204ec09d17a1017e02f8bd0820f1bbc5e841038cda2f42080c34d17a103fe1b18bd081f7106c5e840f9800e118a07bc9bb17a103c61a68bd081cf16c45e840e3800e1752070c82d17a1037e4598bd081b71f645e840d7800e1dca069c64517a103462678bd0818f0f345e840c596ea2f4205ec9dd17a102ee16b8bd08137277c5e8409590c62f42047c0070b4902164e38bd080ff29fc5e8407d95122f4203dcb6317a101e65468bd080db21845e8406b800e0da2007cbc91482003c16e4007800e2f3a027c1070dda0eb404f4047979617a42538171178206dc03d4007977e011c5e1806d179a053c125806b178a01e41a38007168e2cdc431886101622ef420283170c2601fa003cbbd1792001c4a2806d179a01ac5e28bc905ae02c40098613008e2f0c1a3814f049601fc0ca88c90d46036c5e38a49178217b404c8b0105a5001e0588613008e2f0c1a3824b000e013c4a28bc8809f0b5c26f848b0eba013c02a885700f901fe42b848b0eba013c02a807d86aa2702003c04717860d1c0368bcd029e2f2412580070c261b5c058807d1792004c0358bc500da2f3403c8a7f0a920e041b08bc102f61aa45e38945105901f60d481ff040a1b6c5e387eb032a215c245875d06aa013c11489c0808f01b45e6814f1792004c125806b178a01e453f8007177a184c32b804713be1fac5a3876d178e19dc17e8bbf0bda0264047833f107a1b6c575817b040a1e72023c06d179a01ac5e28bc9029e2ef400382dd008e0f4c1028bbf0dae1b6c5208bc6808f2f240368bcd00d62f140408bbf00da2f3403582dd0cee077c03c804703f2079c0fb86d4808f01b40358bcd00f22ef403f82dd0cee077c3098b1f0496001c03e81fb010a064c07f82fd1012011a042c06d179a01fc32b8613163e10841cc8887015101f65e4867705ba2f1403e8a41178d0206469838280ff01b40358bcd178a01e45e48bbd05ba19dc1938a4914fe001c5728ae700fe01e45e48013177a092c00385cb16c221bc5e3887707ce0fd425f84c102c6200c5df407f96a62dec5df807d14822f1a03ec1df064e2924009824b0bda0f9c1fa8099097e130441e887702f6023c32888030db6010401e816314761b0a03dcbbd17820c7c04240798c262f2c253800702461e9a035c007177e2ef40378679159e074c1ff80d700d501be06881808027004c5de406d849612cc00386b5178e20b44a28bc880d7025c5e5406787a62f42030c01303ad008618f8173030a1d2448740178c36062200acbbf1af204ec03540118caa3c5c7818f6907aa089c0d8845d04d9003e4e38bc8801b091415b4005977a2f3c0128015178619c400280e3012e1b5c5df400597a201f45de8245001a2f1c0128021002a2f0c3388bc11c263844422884b0a362f2c0028bd11792274c0404005979e2f2400a8bc30ce22f045e3823b1c26384412080110bea005c00286191001001600b861f0022172c00a8bc30ce22f040dd83c7178e0efc1c9800d17a20084012851b179629fc0078099061610b41be8061000a2ba405d81c704621af428684ff0a0a149c0bd86a1037201fc062884c80c3003c5e38099078e0efc1c98017002217d400a8bc30ce22f0403d884301be18644de8bbf09060b2a00bcbc70022172c00a8bc30ce22f041e383bf072600345e88021004a146c5e58a7f001e02641858061002a2f0c3388bc1178e01ec007823b1c2638441208067002a2f0c3388bc100222f1c2fa807b078e0efc1c98021001e026411d8e131c2209043db87c9083e005c24580bd128a2c7c3b082430462)))) (q (q (ReplayFast.packedGroup 6 0xbbc0748483076501267ea88df0626011a01fc03f01222f1a023cfe7179a2f2c7ea8541030500fe55d8033801638dc1618e4b035a00fc6f5829b05121b9c31d8e73145207c40488f53177a3f9c5e68c5d1f262efc6bc86d704e203ac11f80330a82011c7ea8184808f2f2443f8a1e80672f0418f8bcb008e00cc1ff813c807f02445e68c5d1792287c560887f1936172c5e58945121a029201ccf691e2e08fc106833102fd00c60128e731e060f82005c00b00262f22005c00b178e00d45e44019806e37f410f400b979225140cf80e1007211747b48f55004a39cc01b8dfd1ac6047413c8a29177a067c6bc8e4b177e04ec04381a5047e002c7c98fd70caa3c5c32088310e1e006401f8fe900620e6a01fcf931eaa009473980371bfa358c08e827914522ef46bc8e4b177e04ec04381a500721904418845d1ed2195400c819f00ad00e60058fd71f26195478b80251ce600dc6b1811d0c8220c43878f551bfa09e45148bbd033e35e47258bbf0276021c0d2823f03161fdc014819311be00c416c400b801625140cf8025178a075c01a8f55007222241fe40398caa009473980371ac6047432088311bfa09e45148bbd033e35e47258bbf0276021c0d28f6908ba002c0278fe91f26006402b4035810a287a005c00b006e2f0c4a2819f004a2f140eb8197177a05240a3814b0fca1adc3be8a51177e010404c8650801700dc6fe8bc31ac6002c4a2819f004a2f1400c81d7032e39cc32a8bbd0e6201247c98f031ed20f845df8d7908ba04ec03b87e501fa182435b86770072038405a893f029e37ac725803f11a622bc7aa80350cae021c0b08447034a0e6402b872700c23fa203bcbbd004a2f140cf8bbf0276012422e80371bfa358c6bc8e7300163c0c1f08f691f26047400c81d70caa392c13c8657010e28a40d2803f02c2013c7f4807700ad018603f816a809f00945e28037178605541cf8522807f2ef47c9819f004a2f1402486551e2e39cc01b8dfd1ac6002c78183e10e1e047413c8a2900223da41ea8d79177e04ec7258087034a1f6c093815711be0ccc00c8fd7032601841098f55014500665de80371bfa00940cf804f007e2f246b18d7901822efc09d86551e2e39cc32083f303563c0c1f0870f1f2600647f48bcd1c9609e430d8657010e28a40d2801107aa1f6c18380779eaa02140a6832e809f2ef45df819701320c7c328803d177e065c01f8bc91e06195478b8d63015a1c3c01b8d7901822ef409d8bcf1f2600647f48bcd033e00947398dfd1c9609e41618865010e28a4143898d00220f5420c87db03fa0c1c56f8f550916063a024c0c7177900fe0cf8189179100c632a8f17140a3c0c3ed4019833e00645e48029804a2f140eb8945023500660128bc5033e075c7398655006e37f45e18bbd1e2e3da422e8677028222bc4528d631bd60d7c5df813b17923e4c01c808100c235e40568f5501121c3c5148aaf00523f5c3fb80190c363f9c0d04019806e2f0c0128bc5033e075c00c81411bd62efc5de8bc91f2619dc45288af010200e446b80611eaa00a4018845d1ed2195478b8d63015a1c3c5578fd70fee2f3c06680cb179619bc0cb85791ce604ec6fe835f1af202245148945016200fc22e8f690caa3c5c6b180ad0e1e2abc7eb87f7179e065c5e58579004a39cc5de813b006e37f41af8d79011228a40cf8e4b010e069411f879911be02cc08a834306b2013c7f3403f945a1f8c2918887015206847f3839509f2057c401403188ba3da432a8f171ac602b43878aaf1fae1fdc5e78197179615e40128e73177a04ec01b8dfd06be35e40448a29128a2f140cf81d7178618247258087034a08fc3cc88df016604541a183591fce186c0274029804a2f1401b8bc3033e2efc5e48081128a02c40eb8677114a22bc58f8bcf073e00a4302861f018a148c1e5813880332efc5e78025178a067c0cb8bc901a200643c883f702aa2f2c01881710cdd00c60cb819f179e2ef45e48025178a034400c80311fce1e440aa8bcb027600fc0bc8196807f11747b48025178a01847aa86551e2e00dc0cf8bcf032e358c056870f155e3e4c0aa8fd70fee2f2c2bc81d7051e172c6bc8dfd07e62f0c275810302f61f5c07e817480632ef45e48025178a1e440aa8bcb0af2075c14785cb0162127c0498439026e048401f899303da101c18d8329050e0f2427580490a42076409480f500ed00660128bc5177a2f240308f550caa3c5c01b819f1ac635e46fe83f31f262f0c040813b03ae39cc33b8141007222bc0188197179e2f24193899301a200644a280371786067c058807b095a01fc564852b179628fc12486cd135a02aa03dc197179e2f241938993004a2f1445288af01a2006401b8bc3033e02044a280b1163e075c09f83cb01ce251401b8bc3163e00945e2819f03ae01ec1cf86050c3a04e429140e79796049424f851501da28fc073896880633f9c0a2813f0dbe3c0c01841a191ae1c8408a834306b2237c07782f6828b35e422e8f691eaa195478b80ad0e1e2abc0cf807f17963f5c3fb817a82731adc0a240d188ba3da40128bc5177a2f240308f550caa3c5c01b819f032e358c056870f155e35e46fe83f31f262f0c04089450276075c73987311e0619dc0a082dd127e1a8c05a803901a222bc4528deb01361db404481391452392c19f83d5010e) (q (ReplayFast.packedGroup 6 0x78406381db1fd2009c08a80ad068601bc03981cf01ae072c0508e72805f3f9c0178bbd179a00040078bc30a6625145e3806514c2013404e887306fa025a017c02f004a00ac19e8f93017500be5de813b1c9606d47aa8bc70ba20cf47c980ba80532ef40078dfd1af207941b88f0306b62f0c000867100760cac3848d63128a19545e3845d177e04ec7aa892300ee3e4c0358e730052000c0c34029818600ac71b80591ed237a4725870b07d2018c0f4833d009e0b0c3cc82e707b202ec18783491fce050c1f7817c8013003c5e18533005e019a000cbbd178e2f042fe800100160562000cbc7177a2efc5e78bc102ca121c47780ab02f20c7c2fe8099009616dc00480cf0162000401482970956153c05e804500a9005612682450ee1003e0078015179600dc051808d0122019a01bcbbf02ba2f3200acbbd177e003c0ae8bcd128a032c0428043111201e452480b70115003e0078bc7008e290416e400f977a00dc71b8015013217f40258de905360a243738f930586392c781865501a209d43c582f9177e2a640ae8f1700223f9c1ea89b5007a1f6c05d800f1ea9005605c8bbd006e38dc32082890dce25141618e4b153202047aa80ef05f21e2c00a8d62817303447c982f701722efc0ae804881a32ef472580371c6e0b0c0d68f030c820a2437387090caa1c3c78b8a988173251405c818a819f2ef40fe82870fe503360018188801f000c0074029800600a2065c0030769031e001838c818b000c08f40bd8006038a010c003004102ee00183068173000c0b440b380060bca017c003005d02b6001810c8157000c085409d8006027202fc00300bd029600181068147000c32f409b8006043a03cc00300f1025e001869d17a1025600185aa8127000c325409180060402047c00301fd0176001805c8117000c07d408980060a3a043c00301ed021600180f08103000c070407f8006037a03ec00301b501de001814080eb000c08b40738006034a037c0030a45019e001806680db000c05e406b800602ea032c00301b1015e001809a80a7000c04a404780060212022c00300fd00fe001807c8067000c4704013800601b2003c1d70007000c5e38091179d000e55d800317862f3c5568007006605745df400780062f0c5568bc900ca01145e685411fce00fc73980030262004c71b8057026a11e451480eb1e2e3c0c1ea8655000e3f540018bc31f2606040c2404580062f0c0ae8bbe807f2ef45e780031786019406a830d0ecd001e0038bc701222f3a003cbbd17922f3c2538bbf00062f0c01f8a4110fe001c50c80cd073900fe4a28bc8807b38dc72582c301e500ee0728bbc8007000c5e38091179d000e55d8002805b1954502401d946e1c9414c811480072f3c0018bc5177a2efc0b980cf097e2f1431d8253177a0c3417d81d303a2023a001cbc9179e004c0488bc7049601dc7ea8bbd00ca38dc001801d00062f245e78091178e184c125802d12a20eec1198293058e16741e885ae805b2f240328003179e02445e38a41121a2ef44a28195177e260436b85df00a625ca00ec06f128a048c73981951af201ac00e880501822f347f3828908f20c940758541145200b2001cbc9179e02445e38a41177a0194001803f010e00ec5e78003007e2efc09183db00e500ee01d8951077215442b18233046a1104137860d0e6a01044b3403b9af22f3c001803f177a2a645e48bcf0c7639cc0098e370c820a243738a291c960b0c0d6832101222f1c001803f010203ac385808718ba18c431a8f5300ee3f547c98bbf007a01d40cd8341007601143fb804711be07bc030403d8bbe02c45e4801301223d4c5e386131faa2ef47b48f93063e00f40d9816d0ad63c0c2ba8063008a1fdc02388df0f32246c18e81f4810f2ef436b8bbe81030304556407b83920aa408c8114807b2ef42ef811080072f245e78003178221945de831f01222f1c309824b128a195c0918195177e122c0b386d701162b7c42d8803089e00f4164400397922f3c62e8091178e184c1258077177a01943eb8b0b00062efc09189948007000c4a285330cae048c4e28ac104de06545df85cb046a122c0b386d70116066442d8a4f019a21f42274077979e129c2f4812301f101960328bc717962f245e785e9094e2b0452082dc80cb0fd45e585e9179e129c07c406183820b645e340579bfe087a02acbcb0af208740b787c280a72c2c05c8bc109820b12013cfd71796072410480270229013e0318064809705e418f890b11150116198893900c900b678b8a6b1f263c0c32a8043031900761258bbf068e025c02a86d7016216740224003977e024431d803f003a3c0c00582c300a639cc71b8641051211e451483250496000c0cd8e4b0f1206f2015cbc31bfa0f92001cf931ea608fc78b820d11be3f547b483310fee2f2c02580031fd21504059804f0eb223f2001c23f1e2e083446f8fd51ed20cc43fb8bcb005a000c0a8853b0caa00aa029cde90c5639cc0058e3701d5013e7ea81c90686044a00ec03f10ca1844125892900a618ec62e86350c6200fc23386551faa3e4c0058e370c820a247398bbd003a04741928f6901223d4c23c8a2901d608fc19887f7009d014e0a68bbd06ba02c436b885b007a03340bb8104809f3c0c015401d816218441258191025a0d2c1a3801d00a60aec100838f046e) (ReplayFast.packedGroup 5 0x37417b400d8026011c5e3806508ba003c7aa8f691bfa38dc17283bf0046000432b8015067e00343738bbf1af239cc08e8017100a28a441880eb179a1c2c557801b00022f2c0078bc3015a14cc037401b9bd63e4c5328049025e073417b4015977a004c0078bc30cae0af40238bc7013201b402b876d000e00045e5831505fa091404188770b96058c1584013802a2ef40008bcb000e02cc30f800f17860264009833f19062efc18a801b008a02c43a480c90559006e0098bbf002e2f3200aca1f178d004e0078dfd1c6e0b940008bcb000e02cc3738e4b0c3e0b5400f801b0a6a3f540098045179a3fa45df8d79125220140f282450f1639cc17c898d10623e4c3858a1f019a3c0c7aa81090071004e5de80bf01321d240108877002a2f02006cbbd00360094186824501060032008cbbd00022f2c003800f17862f3c3eb87e30fca1db45e0806f0416059416280890b6e023a004c0011796001c5e3809b007e1bac03f4007801e001c5e08bc30a6600045e5806700fa0e64480805300ea004c037801109b6001c5e080090ed2195c30d801d014e261200ecbcb16162f1c0198a410346016c0438202802300440078bc3000e2f042998066802300045e5805f1799001e009805300fe014c00984db018a00747f48bcd1eaa2f1c0078dfd00d2001c71b82e50dce0b0c7258d7903ca1e2c17c83211e0621545df8f9302123c5c008865507aa02ec3ed803d007500765de800f178600045e58f55178e37f403480071c6e0b9437382c31c9635e40f2878b05f20c847818855014a014c00984db177e0c7c5e78f93049a017c06280670eda3da4102866b00761174020803d155e19440318a4905ee24fc05a804915be219406740018002011c52082dc80032ef40148001177e2f1c2fe8099001e2f0c5e780af003a15e4025800b00ba23bc0b2864707c606cc33783d70ad500765de800f1bfa35e40f283711e060d6c5e180010ce200ec195870902b621547258d630caa2f1c22e8bbf02763d546f481b507d2013c0178bbd1e062f1c22e800f1bfa35e40f2803b17860004338835b0656056c1b8870910aa3d546b18bbf0276392c6f481b5009e018c014802d00ca013403880a11ce600ac0f4833d003a04ac71b401d977a01841618e4b0caa3c0c0078bc3000219c45df813b1af23d546fe830f03aa1b8c1a4801d178e11747c988d4803b00740138fe90012028a016cbbd07de3c0c5e3845d001e37f46bc81e500762f0c000867106b60cac0ad83710e1221547aa8d63177e04ec72581b5009e018c16180290a66251432a8f6905ee042478b800b0fb638dc2e8802d0eb23dc417386e10692))) (q (q (ReplayFast.packedGroup 3 0x27c328401397821f5c18a86510082004a004c0031c962efc066800f1bfa38dc17286e705860dd400483210e16002a009c001179625145858582802335e4060400b9f263d540008f6908ba2abc32a8f031faa1fdc5e5806305ee012446f810900f63c5c0ce400985f21e2c0608d7880072ef40008bcb000e054c5df800b019a121c00481610cae04240018bcd07220f740088a4f13c5000e00180a8801b2ef4000800f1bfa2f0c1df800d004a002c7c98009003239cc6b18e4b00d21fe423c8a29059a00c403b8bc11bd603340288013000600d2009cf69131a3d545df8d7902661174385813b02120ba455783410092) (ReplayFast.packedGroup 2 0xec0238f0305f203cc3848855001500060008005978e011c50f4001977a001c0008bcb0012000c72582c31c6e003c6fe8641001a00143a280f300750036739801101d50026004809b012a00fc0398bbf177a00045e58007008e02cc30f820b01262f3404c800f1786004c5de8099001a2f3c18f80cd10ca)) (q (ReplayFast.packedGroup 1 0x45e78221177d00060028bbd00060264000800f17861f940038bbf129e259c02083151bfa38dc17286e71c960b0c1ba8651043e292416d878b0196) (ReplayFast.packedGroup 0 0xbc9177a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004000000a0000040000054000000000000000480100000a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004000000a0000040000054000000000000000480100000a0000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004000000a0000040000054000000000000000480100000a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 76, 87, 90, 154, 156, 158, 182, 205, 207, 234, 250] 0x40004000000a0000040000054000000000000000480100000a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j9.mp hpred)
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
    exact (j12.mp hpred)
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
    exact (j11.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j8.mp hpred)
