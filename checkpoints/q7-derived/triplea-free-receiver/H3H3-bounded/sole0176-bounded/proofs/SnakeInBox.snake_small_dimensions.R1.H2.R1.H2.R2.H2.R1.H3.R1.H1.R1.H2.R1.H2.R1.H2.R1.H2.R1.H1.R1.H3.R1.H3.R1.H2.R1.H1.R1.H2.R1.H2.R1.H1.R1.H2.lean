import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x157ea8290)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xf61742d853) (leaf 0x1c228430821))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d639c71863)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1c437867) (leaf 0xccd92242))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x17627c4d81b) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1857032aa)) (leaf 0x2023045c8a1)) (.fork (leaf 0x1c61ac31823) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1a625449883) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c236464899)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x15a2ac5182b) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x16f6d729e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe1842f81f) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1101e9)) (.fork (leaf 0x13222443885) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b235469895)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1c62cc558a3) (leaf 0x12b64f278))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21c434829) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x13225c43817) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1fe3846f89f)) (.fork (leaf 0x102a03) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 47 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(inc h 60 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 54 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 35 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x14c8e8)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xfa1842e84d) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de39c718a7)) (.fork (leaf 0x18a29444885) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc36869) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1c23045089f) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x2bb)) (leaf 0x19a32462885)) (.fork (leaf 0xee19c31827) (leaf 0x11c808))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3283505a09c12a24842014) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1f636c6989b)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x4e01c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x17a6ed2a4)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xc21742c851) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1d42a835) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19616c2580b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x3483905a0ac15029451024) (leaf 0x12fe584ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21b43584d) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x1422644b819) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1c23746c8d1)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11e22c0780b)) (.fork (leaf 0x16a2cc4a835) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(start h 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 74 [73, 78, 66, 90, 106, 10] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(inc h 57 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 5, 101] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 114, 18] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x15e6b5294)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x820fc1e83b))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea394718a5)) (.fork (leaf 0x11621441803) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6388f)) (.fork (leaf 0x1de1c43782f) (leaf 0xd0599244))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x14227c4d88f) (leaf 0x124e42482))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x18c711620)) (leaf 0x400608be1702c050040)) (.fork (leaf 0xca18c22825) (leaf 0xb7567236))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1131ef)) (.fork (leaf 0x13225449885) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21d434859) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1622b45588d) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x173ee05be)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xc217c2e859) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19226444809) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c698c7)) (.fork (leaf 0xfa1e43a855) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2b452885) (leaf 0x12d6534a4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1b232462849)) (.fork (leaf 0xf61bc35863) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x116a2b)) (.fork (leaf 0xfa1d43685d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x9211404805)) (.fork (leaf 0x1762dc59893) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 49 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(prev h 62 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 55 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 100 [98, 108, 36] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1696cb29a)) (leaf 0x1762cc5583b)) (.fork (leaf 0xfa1742681d) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3105209411822042882) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e234464851)) (.fork (leaf 0xe21b434851) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1121a1) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca33462845)) (.fork (leaf 0xe21a432829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e2644b893) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3746685d)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x64048)) (.fork (leaf 0x17e2bc5588f) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1548f8)) (leaf 0x1822fc588a1)) (.fork (leaf 0x380400610bc17028020) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15e23c4580f) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23646b859)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x19a32c4584b)) (.fork (leaf 0x2d83b03e06d0d41902602c) (leaf 0xc958b240))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x1b22844c819) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x1560bc15823) (leaf 0x1c236450861)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xc216424819) (leaf 0x420740c815)) (.fork (leaf 0x17e2dc59897) (leaf 0x153ea053e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 52 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(low h 54 [53, 50, 62, 38, 22, 118] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 85] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x15b6af55c)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xbe16c2981b) (leaf 0x16a2cc1a833))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x12621c42883) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1c43784f) (leaf 0xced96242))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x188f0a612)) (leaf 0x1822c450841)) (.fork (leaf 0xda19431845) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1a62cc4b893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1f236464899)) (.fork (leaf 0xf21dc3a859) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023fc788c1)) (.fork (leaf 0x1d62b45588b) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1508f0)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x1f23645c899))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1da3ac718ab)) (.fork (leaf 0x19226444885) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea354698c5)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12c6514a0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1ce32463847)) (.fork (leaf 0xde1b435863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e25c49887) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1fa1f43d875) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1201c02803)) (.fork (leaf 0x1762d4598a3) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 48 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(prev h 61 7 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x14d86a)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1ba1842e81d) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23c4748e7)) (.fork (leaf 0x3105209411021441004) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e2384688cd)) (.fork (leaf 0x1e21c437869) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1121fb)) (.fork (leaf 0x1c230450891) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19231442845)) (.fork (leaf 0xe21a433829) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3e47a875)) (.fork (leaf 0x10f195) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1f43d85b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe218428811) (leaf 0x5d03a)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x17d6f32a6)) (leaf 0x1822fc5c8b1)) (.fork (leaf 0x1c21842c821) (leaf 0x119882))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2b446885) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646b899)) (.fork (leaf 0x108175) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x16e29c51827) (leaf 0x130e5a4b2))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x19e3346584b)) (.fork (leaf 0xfa1c43684d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23dc74879)) (.fork (leaf 0x1b22844c895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237468861)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xf35df258))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x15e23c1780f)) (.fork (leaf 0x16a2944a835) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 46 [48, 14, 110] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 58 5 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1616bb296)) (leaf 0x1822e45a899)) (.fork (leaf 0xba16c2681d) (leaf 0xda19426845))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1d239c718c7)) (.fork (leaf 0x3043085109211421841802) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c2344678cd)) (.fork (leaf 0x10416f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1be27c4b88f) (leaf 0x125e44486))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x2b3)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c31827) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1aa2644a885) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be36c698cb)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023e4788c1)) (.fork (leaf 0x1da2b45588d) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x1776e72a2)) (leaf 0x1fe3045f83f)) (.fork (leaf 0x1c21842f859) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19623c45883) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xf21d42a835) (leaf 0x12589a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x15a29442825) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xf61ac3182b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x10d1f7)) (.fork (leaf 0x1b22644b895) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c237c6e861)) (.fork (leaf 0x1fa1f43685d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11e21c07807)) (.fork (leaf 0x16a2cc52895) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 50 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(start h 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(inc h 56 7 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 48 [47, 44, 112] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x16c6d129c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1be1842f85b) (leaf 0x19231444885))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1f23a464869)) (.fork (leaf 0x14e23c43883) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b635c69853)) (.fork (leaf 0x1e21c436831) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x10c145) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1c629451883) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1131c5)) (.fork (leaf 0xf21c434829) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1111f5)) (.fork (leaf 0x16e27c4c897) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x7c078)) (.fork (leaf 0x1822c456891) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x181efc5f6)) (leaf 0x1822fc50841)) (.fork (leaf 0x1c61ac32863) (leaf 0x11a804))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1622844888f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1762bc568ab) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1c43786b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f23a46c879)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0xf216424819) (leaf 0x14226410819)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 53 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(prev h 59 7 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x15a6ad558)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xbe16c2984b) (leaf 0xe21a418829))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1d638c51863)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc3382f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x18210418821) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x17626c4581b) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1887092ac)) (leaf 0x2023045c841)) (.fork (leaf 0xd219431825) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1a626c4b893) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1f23846c859)) (.fork (leaf 0x106a0b) (leaf 0x12789e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1706d929e)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1822e450899))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1161e9)) (.fork (leaf 0x19226444887) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x2023f47687d)) (.fork (leaf 0x1c62cc51883) (leaf 0x12be5049e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1ae32463847)) (.fork (leaf 0x1d21e434829) (leaf 0xc057923a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e2644b817) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x104a07) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x16e2d459893) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 48 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 61 6 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(inc h 54 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03404805) (leaf 0x1656c3298)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ba1842e84d) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3105209411822042804) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1a233464891)) (.fork (leaf 0xe21bc36831) (leaf 0x123896))) (.fork (.fork (leaf 0xca13422805) (leaf 0x10ea1b)) (.fork (leaf 0x1c230450899) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2bf)) (leaf 0x1aa32462885)) (.fork (leaf 0xf21c434867) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3846e8db)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe218428849) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13e6754e8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x153876)) (leaf 0x1171bf)) (.fork (leaf 0xc216428821) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xea1942a835) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10714b) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x10f1a5) (leaf 0x1306594b0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1c436865) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1422644a889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1c23746c861)) (.fork (leaf 0xfe1ec3783f) (leaf 0x12c828))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x12223c0880f)) (.fork (leaf 0x1ea2e45a835) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 66] (by decide)),(inc h 51 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 46 [48, 38, 110] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(start h 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(pinD h 58 0 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x14b866)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xfa1842e85b) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1de3a4738e3)) (.fork (leaf 0x12621441803) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1de1fc37867) (leaf 0xd159b244))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1be27c4d88f) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x158900)) (leaf 0x400608be1782e050040)) (.fork (leaf 0xde1a433863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc768d1)) (.fork (leaf 0x16a25449885) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1f21e43a859) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023f4708c1)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1766e52a2)) (leaf 0x1fe3045f8af)) (.fork (leaf 0xc217c2c851) (leaf 0x2023e4608b9))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1d638c658ab)) (.fork (leaf 0x19623c4688b) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c69897)) (.fork (leaf 0xf21d432855) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x16a2b452825) (leaf 0x12de544a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac3182b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13225c4a889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x3a05406805)) (.fork (leaf 0x16e2cc51893) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 63 1 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 56 5 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x14e8ec)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xfe1842f85b) (leaf 0x1fe3bc3f86f))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1f23a472869)) (.fork (leaf 0x18e23c44887) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1151d1)) (.fork (leaf 0xe21b428831) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x105145) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1c62ac528a3) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0xd219424829) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d45a875)) (.fork (leaf 0x16e2644b893) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1151dd)) (.fork (leaf 0xfe1ec3585b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x73)) (.fork (leaf 0x17e2bc5388f) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1816fb5f4)) (leaf 0x1822fc58841)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1422444788d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23846c8d5)) (.fork (leaf 0xf21dc2b837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x34c3985b0ae15029c51026) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1ba3346588d)) (.fork (leaf 0x10716d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x2023e4748d9)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1c234450861)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e2cc53897) (leaf 0x1546a1540)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(cycle h [55, 63, 119, 127] (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 3 (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(prev h 59 6 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 115, 19] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x14a8e4)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xb614c2581b) (leaf 0xfa1d41e835))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d2394718a5)) (.fork (leaf 0x12622c42883) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x19e32c6388f)) (.fork (leaf 0x1de1fc3886f) (leaf 0x122814))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x11419b) (leaf 0x124641274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1578fe)) (leaf 0x20230450841)) (.fork (leaf 0xea19431845) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1a62cc4d893) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1b23244c859)) (.fork (leaf 0xf21dc34859) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1d62b45582b) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1736df2a0)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1be1fc2f857) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19222442809) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x15a29451825) (leaf 0x12ce524a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1d2324638c5)) (.fork (leaf 0xda1ac3184b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e27c4b817) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x10a20c02803)) (.fork (leaf 0x1762d459833) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(inc h 55 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1686c929a)) (leaf 0x1762cc5589b)) (.fork (leaf 0xba1542681d) (leaf 0x1f23643c859))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e2384688c9)) (.fork (leaf 0x1e21c437851) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a19422805) (leaf 0x2023f47d8f5)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1aa33462885)) (.fork (leaf 0xd219c24829) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x114195) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x43)) (.fork (leaf 0x1622bc5588f) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17e6f52a6)) (leaf 0x2023045f8b9)) (.fork (leaf 0x380400610b816028020) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3b47286d)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c64899)) (.fork (leaf 0xfe1e43b857) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1ce2dc53887) (leaf 0x13165b4b4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b63346584b)) (.fork (leaf 0x1da1c43684d) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23d4748b9)) (.fork (leaf 0x1b22844c889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1c2364688a1)) (.fork (leaf 0xfe1dc3783f) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x3a06c0a813)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 52 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 58 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1626bd296)) (leaf 0x1f22e45a899)) (.fork (leaf 0xc21742a84d) (leaf 0xc216428849))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x12a23442883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e2344678c9)) (.fork (leaf 0x108a0f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x126645488))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x2b7)) (leaf 0x1aa334648c5)) (.fork (leaf 0xde19c31847) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be36c6989b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x42004)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1528f4)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1c21842f851) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19626c4788b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1d432855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1ca2d452825) (leaf 0x12f6574ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1141f7)) (.fork (leaf 0x1422644b889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c237c68861)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1322240c809)) (.fork (leaf 0x16a2cc52835) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 50 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(start h 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x14f86e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1be1842f857) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d03e0780e91cc39054068)) (.fork (leaf 0x14e25c47887) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b634c49853)) (.fork (leaf 0x1e21c434851) (leaf 0x124818))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a424829) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x16e2644b887) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1822c456831) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1558fa)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1c61ac33863) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1a625c4a893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc2b837) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1762b4558a3) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc3582f) (leaf 0x121812))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0x1f23645c879)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1d639471863)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x820f41081d)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 54 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x157ea854e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba16c2981b) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ce38c51863)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc3384f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17626c4981b) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x15687c)) (leaf 0x1822e450841)) (.fork (leaf 0xea1a432863) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1a62cc4a893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23846c899)) (.fork (leaf 0x105177) (leaf 0x12781e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1762b45588b) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x16fed829e)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1be1fc3085f) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1131e9)) (.fork (leaf 0x19222443885) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ba354698c5)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19216424809) (leaf 0x2023f47a87d)) (.fork (leaf 0x1c62ac51883) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1ae32463887)) (.fork (leaf 0xf21a424829) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x10317b) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xea15429845) (leaf 0x790da1ac35061092)) (.fork (leaf 0x16e2d4598a3) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 47 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 54 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x164ec2298)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xc21742681d) (leaf 0xc21742884d))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee39c718c7)) (.fork (leaf 0x18a2944a885) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc36851) (leaf 0x123816))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1822844c891) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x2bd)) (leaf 0x19a32462845)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11c888))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x54028)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x17aeee2a4)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x1c21842e859) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x15a23445885) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ea1f43a835) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x10e1a5) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x3a06c0d019231862088)) (.fork (leaf 0xfa1b43584d) (leaf 0xc6585308))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1b22e44c897) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1c23746c8a1)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xba1340e80d)) (.fork (leaf 0x1ea2d459835) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(inc h 51 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(start h 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(filled h 19 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(inc h 57 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 76 [75, 92, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x15eeb6294)) (leaf 0x1822e45b899)) (.fork (leaf 0xc21742d84d) (leaf 0xfa1ec1e83b))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14624c42883) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1de37c6788f)) (.fork (leaf 0x1de1fc3786b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1be2844f88f) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x158880)) (leaf 0x400608be1782c050040)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x114a27)) (.fork (leaf 0x16a2644a893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1f21e43a869) (leaf 0x128820))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023f4788c1)) (.fork (leaf 0x1da2c4568ab) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x151872)) (leaf 0x1822fc5b83f)) (.fork (leaf 0xc217c2e851) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f63ac718ab)) (.fork (leaf 0x13623c4688b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1e43a835) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac3184b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1422644b895) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xefdd8256))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x11221404805)) (.fork (leaf 0x1762dc59833) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 49 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 63 0 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x14e86c)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xc217c2d84f) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1f23a4728c9)) (.fork (leaf 0x12e23c44887) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1e21c436869) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023f47d87d)) (.fork (leaf 0x1c629c528a3) (leaf 0x12964b494))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x19a31442845)) (.fork (leaf 0xf21a432829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13225c49887) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b83806e8da1a83304e05c)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x6604c)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1816fb2a8)) (leaf 0x2023045f8b1)) (.fork (leaf 0x380400610bc1702c020) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3b46686d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21dc33837) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ba334658c5)) (.fork (leaf 0x10616d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1f23d45c879)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x20238468861)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1322540c815)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(inc h 59 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x14a864)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf616c2984b) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1d2394718c5)) (.fork (leaf 0x14621c42883) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1c43782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x10d19b) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x15787e)) (leaf 0x20230458841)) (.fork (leaf 0xda19431825) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x1a626c49883) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1f236464859)) (.fork (leaf 0x1f21e43b875) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2023fc708c1)) (.fork (leaf 0x15a2ac4582b) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x172ede2a0)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xfe17c2b84f) (leaf 0x202384608a1))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13222442809) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea35469895)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d47687d)) (.fork (leaf 0x15a29451885) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x19231c43847)) (.fork (leaf 0xf61b435863) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc5b877)) (.fork (leaf 0x16e25c49817) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1fe37c6785f)) (.fork (leaf 0xfa1ec3685d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2a04c02803)) (.fork (leaf 0x1762d459893) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 49 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(inc h 55 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x14d8ea)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfa1742a84d) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3105208c11021441004) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc28831) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x1181fb)) (.fork (leaf 0x1c230450821) (leaf 0x128649490))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ca354668c5)) (.fork (leaf 0xf21a433829) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x111195) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1fa3846e8d5)) (.fork (leaf 0xfe1f43d83b) (leaf 0x129822))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x60040)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17def42a6)) (leaf 0x1822fc5c8a1)) (.fork (leaf 0x1c218428821) (leaf 0xb0559232))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15a2344280d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1e43b867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x16e2bc53827) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1d636c668cb)) (.fork (leaf 0x1da1f43886d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23dc5c879)) (.fork (leaf 0x1422644a819) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1c237450861)) (.fork (leaf 0xfe1dc3785f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb215424819) (leaf 0x19e23c2780f)) (.fork (leaf 0x1ea2d452835) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(filled h 31 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 58 6 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x161ebc296)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xfa1742d81d) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1d239c718a7)) (.fork (leaf 0x10d183) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c2344678c9)) (.fork (leaf 0x10616f) (leaf 0xd259d244))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x2b5)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xee1bc33863) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e23bc68871)) (.fork (leaf 0x13225442815) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023c4708c1)) (.fork (leaf 0x1622b45288d) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x152874)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xc217c28821) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15626c4788b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be35c69897)) (.fork (leaf 0x1ea1e43a835) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1ca2d452885) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xd618c2582b) (leaf 0xc458123c))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x112a23)) (.fork (leaf 0x13225c4a819) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c237c688a1)) (.fork (leaf 0x1fa1f43683d) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xb21240c809)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 50 6 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 0 1 0 (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(start h 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x16ced229c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe1842f857) (leaf 0x15a29446885))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x18e23c43883) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ae34c49853)) (.fork (leaf 0xe21a428831) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1c62ac538a3) (leaf 0x12a64d498))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21e438869) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1161f5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x12a824))) (.fork (.fork (leaf 0xb215429845) (leaf 0x7f07e)) (.fork (leaf 0x1e2304588ad) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x15587a)) (leaf 0x1822e4588a1)) (.fork (leaf 0x1c619431823) (leaf 0x11a884))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23bc7586f)) (.fork (leaf 0x340580a012223044010) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235464899)) (.fork (leaf 0x1ee1fc3b867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1d62bc568ab) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3346288d)) (.fork (leaf 0xe21bc3584f) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23a45c879)) (.fork (leaf 0x3605009912c25044018) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1ce39471863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 53 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x15aeae55a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf617c2d853) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1da3a4728e3)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1de1c437867) (leaf 0xce595242))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x188f0a2ac)) (leaf 0x202304588a1)) (.fork (leaf 0xea1b432863) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a625c49883) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1c23644c859)) (.fork (leaf 0x108177) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1762b45582b) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1706d95b0)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1c236450899))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13224444885) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba35469895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x2023f46e87d)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce32463887)) (.fork (leaf 0x1d21a424829) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ae2644b817) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x16e2d459833) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 48 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 61 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(prev h 54 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x165ec4298)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xfa1842e81d) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3105209411821441004) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc34851) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x110a1f)) (.fork (leaf 0x1822844c821) (leaf 0x127e48276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x63e)) (leaf 0x1ca32462885)) (.fork (leaf 0xe21a433849) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x10e195) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1f43d86b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe214424811) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13ee764ea)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1538f6)) (leaf 0x118a2f)) (.fork (leaf 0x1c21842c851) (leaf 0x119802))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15a24446885) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23846c8d7)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x16e29c51887) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b43284d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc748b9)) (.fork (leaf 0x1722844c895) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1c2374688a1)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1ea2d452895) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(inc h 51 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(finish h)⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(pinD h 58 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(up h 76 [74, 80, 92] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x14b8e6)) (leaf 0x1f22e45b899)) (.fork (leaf 0xc21742d81d) (leaf 0xa213424845))) (.fork (.fork (leaf 0x16210418829) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14621441803) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1a233c668c9)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17e27c4b88f) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x18ff182b0)) (leaf 0x400608be1782e058040)) (.fork (leaf 0xee1a433863) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23bc748d1)) (.fork (leaf 0x16a2644a885) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1f21e434859) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x2023e4788e1)) (.fork (leaf 0x1da2b4558a5) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x176ee62a2)) (leaf 0x1fe3045f89f)) (.fork (leaf 0xc217c2c821) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15623c45883) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21d432835) (leaf 0x12581a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1ca2b452885) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xf61ac3184b) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1722644b895) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x9a11406805)) (.fork (leaf 0x1762cc51893) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 88] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 63 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 56 6 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 74, 92] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x16bed029c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc217c2d81f) (leaf 0x13225444885))) (.fork (.fork (leaf 0x101133) (leaf 0x1f23c4748c9)) (.fork (leaf 0x12e23c43883) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ae35469853)) (.fork (leaf 0x1e21c436851) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1c62cc528a3) (leaf 0x129e4c496))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x10e1c5)) (.fork (leaf 0xf21c434849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x13225c49817) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1181dd)) (.fork (leaf 0xfe1ec3583b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xf3)) (.fork (leaf 0x1822c4578ad) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x181efc2a8)) (leaf 0x2023045f8a1)) (.fork (leaf 0x2003085e0b816028020) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3345686d)) (.fork (leaf 0x14224447889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23646a899)) (.fork (leaf 0x1ee1e43b837) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x10d1a7) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3446688d)) (.fork (leaf 0x10a16d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x10413f) (leaf 0x1f23a46c8b9)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x20238450861)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x13225c0c817)) (.fork (leaf 0x1ee2dc59897) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(inc h 53 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 59 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 124 [116, 108, 92] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x15deb4294)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf616c2981b) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x14622c42883) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1de33c6588f)) (.fork (leaf 0x1de1c43784f) (leaf 0x122894))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x11519b) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x18c7112ae)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xea19431825) (leaf 0x11b886))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x1a62cc49883) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1f23644c859)) (.fork (leaf 0x1f21e43b859) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1622b4558a5) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x173ee02a0)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x10aa13) (leaf 0x1822fc5c8b7))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1de3ac718ab)) (.fork (leaf 0x19226448889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfa1e43a865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x16a29451885) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d2364648c5)) (.fork (leaf 0xda1ac3182b) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e25c43817) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1151df)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x12b826))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x5209404805)) (.fork (leaf 0x1762dc598a3) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 49 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(inc h 62 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(inc h 55 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x168eca29a)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23c4748e5)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c234464851)) (.fork (leaf 0x1e21c437831) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1101a1) (leaf 0x128e4a492))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1ca33462885)) (.fork (leaf 0xf21c434865) (leaf 0xbc571238))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x117195) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc3)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x154878)) (leaf 0x1822fc5c841)) (.fork (leaf 0x380400610bc16028020) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1da394668ad)) (.fork (leaf 0x11318d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1e43b837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x16e29c43827) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b43284d) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23d474879)) (.fork (leaf 0x14226444819) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c236468861)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1a624c29813)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 52 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x14c868)) (leaf 0x1f23045c899)) (.fork (leaf 0xc21742a81d) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1de39c718c7)) (.fork (leaf 0x14a25442883) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e2384688cf)) (.fork (leaf 0x10c16f) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1822844f899) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x2b9)) (leaf 0x1ca334648c5)) (.fork (leaf 0xde19c31827) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1f636c698cb)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x4c018)) (.fork (leaf 0x1da2c45688d) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x179eec2a4)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1c21842f821) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1962ac4788b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1d432835) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1c43686b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1b22844c897) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c237c50861)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xd212414809)) (.fork (leaf 0x1ea2d459895) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 66 [65, 74, 82] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(start h 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 57 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x14f8ee)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe1842f84f) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x10e1e9)) (.fork (leaf 0x18e25c47887) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1e21c428831) (leaf 0x124898))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1c629c51883) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x19e32463847)) (.fork (leaf 0x1d21c434849) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1ae2644b887) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xb215429815) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1e22c456831) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x184f022aa)) (leaf 0x1822e458841)) (.fork (leaf 0x1c619c31823) (leaf 0xb4561234))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1a626c4a893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x15a2ac5188b) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1c43786b) (leaf 0x121892))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ca38c51863)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x12d82a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xc21741081d)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1576a754c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 60 6 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x338a079c0f319a103be0778cbe8043008464940e581ca3202082c0e518fd040e84c8c6a82032e74080c02d02032f2401740ff8a4603fe2f5847481fb1c9c5cf4035806a2e7207dc291174d03e60f58ba281eb033407ac0c901eb1bcc07ac6491739018e236806380c611c2000cf85000300047c340e99c6203a606a8e328037039c00dcd6b0037006c07440e78186039e07380f48037039c00dc01b1a6d030e07b80c381863452073c0c301cf039c68c40f79a1a03de68780cd9742033606680f7973a03de34d8b9e81eb34cc07acd4b1a79030e06180f581d63412061c0c301eb031c67a40c3812e030e0618ce4812f03cc04bc09719a503ce66580f3999a01fe5d0807f80fe03ce5ce80f38cd62e9200bc0f1002f005c6dc40f19b5603c606b8dac802f005c078c01b01e3039c078cda701e33654078cd3d01e303c4079cd4f01e734d4079cd3701e73494079cd1701e7343c079c6d3173d03c607680f1802e03c604b80f1818603c606380f181ce03c607580f19b4e03c669e80f19b5203c66c780f19ae203c66bf80f19ad203c607880f399a603ce67280f381e603d667a80f59a0a3462079c09701e7030c079c0c701e703ac079cd9301e735a4079cd6b01e7355c079cd4b01e734cc079c0f101e7334c079cce501e733d4079cd0501e73454079cd0d01e704dc5d040f19aae03c66c980f1999603c609c8ba0802f03b400bc0171b2103b66c180ed81a6361200bc01701db35c46c040e99a7a353a00dc0e70037006c68e40e781ce03a60758d0681cf039c074c0c719ed039e06180e781ce339a00bc097002d030e04b80c38186335204bc09701d303bc6604097812e03a601080e981ca03a665580e9995a03a665080e9994603a664980e998fe03a663c80e997a631ea00bc01701d3030c074c0e701d3006c074c0eb01d3031c074cd6f01d334f4074cd4f01d335b4074cd5701d33354074cce701d333dc074cd0701d33474074cd3701d3345c074cd1901d33434074cd0501d333d4074cce501d3334c074cccb01d304f45d0401b803603a60758d088037006c074c0c719f1006e073801b803633a2073c0c301cf03c466c40c38186039e0778cc28187025c061c0ed1961025e010809781d23252010cc8d0043030c6474017802e00866a98d3c802f008400bc0f1002f006c00bc0eb002f031c00bc0ef002f03a400bcd39002f34ec00bcd23002f349400bc097002f330c00bccd9002f33a400bccf9002f342400bcd1b002f347400bcd0f002f341c00bccf7002f339c00bccd5002f330400bc01701cf3254073ccab01cf328c073c6d5173d005e6468017802e323a04bc0ed012f03a404bccaf012f32c404bcca3012f325404bc097191d0086073802181d60086063802180360086078802181de0086076802181d2008607280219a3e008669080219a1a0086684802199f20086674802199ae008666c8021999600866618021995e008665880219942008664b8021804203ce63c8c7e81e303bc078c0f1198903be65c80ef818a32ea073c0eb01cf039c68540eb99fa03ae0018cfe81cf031c073c0e719f5031e67680c7818e33ba073c01b01cf039c675401b81ea006e078801b99b6006e66e801b9996006e662801b9972006e00d8cba81cf039c075c0f519bd039e07580e781ce3322075c0ef01d703ac65b40ef81e603be0778c9e81e703dc079c0f3191503de85280f7a14631da07ac0e701eb03c466340e781d6039e0738cb481d703bc075c0eb193903be07980ef81de3222079d0a301e7428463a40f181ce03c60768cb281cf03ac073c0e7193503ae07780eb81d6321a077d0a101df427c63940ed81ce03b60748c9881cf03ac073c0e7190903ae84f80eba13a31c2074c0e701d3039464140e7a13a039e84d8c6e81cb426c072d09918d9038e82c80e3976a414a005c00b1e0d03860058f0481bf3c0c005cbad1df50026004800b9866002a06ec00901bb30c400540078012001e617800a800b0014003cc2b000d036e00280db9852001a06cc00501b3309c00340d78012035e601800a80070014001cbef000d0006000800397d6000a06ac00101ab2fa400140d38002034e5f38002818f0004063cbe50005031600080c597c2000a061c00101872f6400140c1976e03065d78bc6817f2ed405fcbad178902f65d780bd976e2f0a05dcbad01772ed45e040b594a6002a059ca51001502c6513800a815b286c00540ab933e001a054c961000d029e4af8006814b255c00340a3921a000a050c687000d027e3408006813b19f4003409b8cb2000a04cc63b0005025e3198002812b1364004409389aa0022048c4d10011023e2678008811b1334004408b89960022044c49f0011021624d800881071244004407b891e002203bc48d001101ce244800880e3121c004406f881e0012036c409000901ae203800480d30ffc0024067879e0012032c3c90009018e1e3800480c30f0c002405d8782001202dc3bf000901661dd800480af082c000405183320022027c1970011012e0ca80088093064c004404583220022021c18f001101060c68008807f0584000403d82be000201dc157000100e60568004806f02ac002402b81520012014c0a70009009e0518004804b0254000401d80d6000200dc069000100660328000802f010c0004015807e0002008c03b0001) (q (ReplayFast.packedGroup 6 0x236c5d8416981a605a216ec5ff17750b663028bba85af24245d942d58b462ee2168c5a117710b3e1838baa859b0c345d542c78c5e2e72161c62b173905360a68ba085831bcc5cf42bd8df62e7a0a7c14f174105460a88ba0857703641e2414b82962e82158c6f9173d00b60168b9c855f237c5d842a391b22ec214dc4210bb90a661ce8540852f192c5cf429591fe2eca0e2c0d9129904f609e81c484232e8c108c4b903c1035606a821085271084148c39d08d900860108ca68437086c725428f84363932146ce9d1d4d0a2e74e8ea885133a7475542879d8e3b3a142cec71da10a0e7638ed284d709ac76f427f84d63b8212fc25f1f6509f612f8fb484af095c7f1427984ae3f92128c2512025085e10b9026849f093c81842778436393a139c26b1dc5093612690808037006c6e44235846a418a117c22f20d9005e00b8de284e30674138c1a5017d04f62b8813d827a2ee2137c1e5056909b65d0826d883609b6096814e83e326345cf4131974204c603f81318cd207c208fc1a31739041603f80f0820702e405d40f38c522e72078c7a1174903be5c9811e81db04c405d40e59a7a351a00bc017003703c400dc01b01cb030c072c0f701cb03ac072c0c701cb025c072c0f301cb03bc072c02101cb329c072cca301cb2e8c072c0e501db2e74076c0551941039600d80e58186039607b80e581d6039606380e5812e039607980e581de039601080e5994e039665180e5973e03963258ca08037006c072c0e701cb34f46a3401b803603966d280e5821203966b88d7c80430084072c0e501db040c076cc6901db319c076c10501db31e4076cbcd18f5006e076801b9ae2006a10dcba30437390410dc21b1c8509ae135826d975609b676b826d85aa3b52135ced704d7076c76a425f9f56097e06c8fac84af2e8412bcfdd04af10a47ed4251a0160946003900c842f408410bc217203d093e814824f801240aa126d07d049b073483d4235a0b608d611a824d977209362ad905c846b416c11acaa920b908be832822fa0ce08be11781c5838a2eea117c22f046b08d45dc424b817e092e0b6824b8952150a0a4c6910179016e0b6813280672e84019c14d00670524019cbed006711b4019c4710067018c019c05b006701b405d4031806600c65ea8030848f011c5de4245838e09160de8bbc84873c24121c8a31e1508fe791823f9e4a08fe465823f917e2efa11ec1c3031508ee4038ba684732ecc11cc8a1047319a44824237817608de03385a484631f1c118c231174d08d683282358ae2419a119d08d211d08be832822f827a419a0f1c7c103c5089601b80ba836f1bdc5cf41b3836e06ce0d98bbc839708945dc41b98372072e0e580be844b154c2cc42199a4608663628d2481a303441e242178976085e25f82179772085e51c8bb0841f2f540a6420d97660836481820d98b22402105c4170417107c05d42098c4a2e72103c0ef01e508161f7846c84073c24101c8b31e1508065d0820183ca080605d82018172053a0ffc1e503ff02ec0ffc229056107ee05c81fb819e07b20fccba103f306540fcc14d03f3033c0f241f58d6a07d636180bc83e716e405d41f1832a07c60648b9c83df1bd45cf41db85ce076a0f6c43503db10ec05d41eb974e07ae40481eb9886200207ec0fd03d7109c0a741e58246079609680ba83c72e9c0f1c84303c7203c40441c38386078e0da80be80bf1bcc02fc05f03c719445d841df884e06520eec2df03bb0bc40eecbab03b7214c5d341d992da07664bd80bc83af26340ebc9890b3507565d581d582fe07561628306837706ec0eac1c1177907160e281d595a62e9a0e9cba103a701f40a541d190322e7a0e7c4411779073658981cd8b762eea0e2c13d038b15dc5dc415382a62e820d8c6fd173d06861478ba68333166c5dc4197842a2e8a0cac1491741064e53887a082cf1d540b341919746064625c81e2831f1edc0c7c7b9177d063645086248317078c5d14189833e06260d4816c830f2e740c3cbd7030b00c45ce418183023efa0c1c1811f81037606e901c83033edc0c0c0db1f71037680a80dd81ba405a0bdcba302f703e40bdcc0503c905e629a81798a62079a0adc15b1fad05de0ad8fd882eb3f9c0bac4431fd105ce81e81738a1a40fa0b8c007092505b6280816d89f202fa0b5c0d902d715441e241679746059e25c81e482b32eec0acc5fd02b305640b3c501017d05960f28ba282c7152c0b1cc050a8905861ce847082bf2ee45c8415d8f4a2e920adcfcf02b700147e841598bfa0566048860082af01e40abc0751779022604480be828312dc0a0409394e6024e2768bb2811f023c049c0930a91051e0c08ba0828b15240a2cc250a85027604e80bc82830e942a1413f817a04fe3e2813f8d6a201a09ecacb027b2b0c09ecba7027b15fc5dd413b89722e8a09bc753026f1d2406041358eaa2e92099c603177504be1f2812f87b602ea02fcb9f00bf014c02fc05f025f2e74097c6970de504ae3008bba823f05fc5d54117a12e429a000c0011f2104560008f8e822700047c640e981d238fa088c0e91c79043e0748e3a802f005c6e640f181e236da086c0f11b69042e0788db281db03b46c7410981da3632083c0ed1b15006e00d8d7e81cf039c6b340c3818634ba07bc0f71a2503ae0758d02818f031c6794097812e) (ReplayFast.packedGroup 6 0x2ef20e2c89d0389005e00d80179bce005a061c235018735c406142919f860a460f88fc484ff40d413fc0932065006e00d81ab84fe06ae5ce81ab974606ae6de81ab835636ea13fcba504ff36f413fc7591b7508d611a8ba284af095c13fc27f176106b678481ad863e3c2a0b8c1ad02e100660ca80198032053a02dc05b17750a3e064825c813f0b0c04fc09f04110a362118290851712dc145c3a50a810a2606082e2838f06740e3427d896609f2143c1f705650a162b5819885073c24141c3271e1509fe784827f91523c2a13ec4ab017d09de0f2827684f3097c0ca427782a609de5f1814e820b04140ca4273883209ce21680ba80bb01740f2426b936209ae5d0826b88462eca12fc07f01e103063b880c18ed2030212bcf0904af0c6478542518f7a2e92127cba1049f07940a7424d819a0b02123c215062109165dd824583ba0be211ec1dd177508de5e78237835208f211acca1046b0154651416b8d2e05ae32482c0810b021405f40f3973a03ce079816b987a0b1a031c06302d71c940b5c72702d72e440b5cbb902d72e8c0b5c4b902d72e840b5c42702d7154c0b5c1a102d716cc0b5c12f02d711cc0b5c16b046b053c11ac2a504c504c609880f0838f088413341a19742068605c81a1829e068601b8262832703340c9c0c90411052634c814882d7033c11b408987b6071a031c063110d01ae3f7806b819201ae0d1806b981209a2031c72500c71c9c031cba100c7109c031c08900c705ac031c06300d72e74035cba500d70324035c19500d701fc035c07d00d703c4035ca711765018e5d280639742018e2138063831a018e5d98063873a018e149806388e2018e031806b87ca01ae0358200831b19a40c940fd81fa2e720b5cbb9172104d65d880fd8c92063204cc4270133048c04cc20f013304bc04cc0cb02d5022604480999746026604c80fd896603f62a780fd8e4a03f609a80fd974203f621380fd8e4e03f627280fd82e203f65d280fd8ea203f65ce80fd81fa068619481a0841f048c107c1e5041f04bc0e3c473038f019c16a41a19742068603781a1824606860f281a1825e068623981a180ce16920b3c47302cf307423840fd974203f621380fd8e4e03f610780fc81ab177c06ac5e5034102665dc8b90811304d4044c72501132e84044c42701131c9c044c2350113053c044c195011301bc044c15f011300fc044c08901332e9404cc75101332e7404cc09901ab059c06ac39701ab14b406ac07901ab006406acba301ab16c406ac2a901ab0a7c06ac17901ab03e406ac0d50367011c0ab4167884e059e236816780c6059e1f281e48133109c04cc53f013311b404cc06301330f940f240898e4a02263938089974202262138089846a02260a7808982be02260ca80899746022609a8089897202260d98089872e02265d280898ea202265ce8089811202663938099974202662138099829e02660ca8166807f00fc04cc1190131059e10981678ea2059e5ce81678752059e1cb81678032059e2d881678236059e5de8167837a059e02381668367109c0d9c46d0367018c0d9c3e503c905e60d98179848a02fa044c07901130064044cba3011316c4044c2a501130aa4044c11b01130a7c044c08902f315240bcc1bd02f305e40e3c24d048d06f603c81bd836606f605f81bd838e06f60de8156811301e4044cba301130224127c1e7049f011c127c01f049f055c127c0d7049f141405f424d81aa0936290824d8a0a09360f3824d817e093600f80d6811306cc0444235974a08d63a88235973a08d60648ba0801f0074007c00f177908be10b8ba6843701fc0a64217842e2e8a102c3a50409085e0e181e8831f01fc14a405580aa063e14b8b9c816f02dc0c7c0cb0175026e0f68099825e11ca04bc099012f026c0c740218042025a061c0210185039e0108216810f113c04340c38186039a10bc0c31ac1025e04b8d5c840f081c84340e3a08a038a06ec0dd207505de0bb8ff280033dac00041839e763d4a005c00b1e3d04460c18110820f399c73f40e99c2e03a200bc0171bf5039e0738106812f025c6a1415b82b63fba04bc0971a51030e04b80c2840f41dc12640e3a09e038a06ed00101b905de7cf817680033e0400041159efa0452089cf790225002e77b800a81c33bcc07040df9dde037a088cec50221043e760810e81ef3aec07b41839d360a220c0ce9505150436748828c81d338b407440eb9c5203aa063ce25018d042e6d0810c8213367408541079afa0422072cd7b020d030e06180e4804300841034117a126045a071c22f01c7038c11a40dd849e037610b80dd81ba0606804825082ef05dc13c415b82b6095a0bbc18302ed056e0c0815a8307060c7e6418183023f2a0c1c25f0305060610d818084bf3ea413e421b9f4e097a088c28304e5043e142827e81ef0a1c13540e981d209da075c111051d031e087821a812f03dc04bc0eb012f025c06341f187e6077e0f88bb083371c9c0ef40fd81fa2e8202fc05f173d0366274829a81a30364068417982f22e8a040c07f010100c60188b9c830f061c01a40af800602ba06bc0d703350be62fe8bba85ef1e945d242f591322eaa069c0d30e390bce2cc8bb8805f00bc5ce41e983d22e8a0f3c1e7174507860f08ba285e3200c5d342e790162e9a171c809174d0b864028ba685bf))) (q (ReplayFast.packedGroup 6 0x24c059c0b3031701fc0c5c66903172e740c5cba1031703240c5c02d031700bc0c5c05303172e7c0c5cbb1031707e40c5c20903172e7c0c5c819031704f40c5cb8103172cb40c5cbbb03170f940c5c56f03172e9c0c5c24d0317062c130c1f504c307bc130c1b704c321dc130c7e10475062e002818b8176062e01c818a849b1a740e2420989ce08265d98209974a08263348209973a08260d28209974208260388209851e08261328c06816704f4059cbb901670bcc059c1df01672ecc059cb8101672cb4059cbbb01670fbc059c56f01672ec4059c20d016702ac059c0b304130824126c0f1049b0934130c27304c30334130c25d04c309846034273973e09ce5d38273902609ce0e28273818209ce0fa827390ee09ce11d8273974209ce1158264849b2e7c126cba7049b204c126c7dd049b1fa4126c1c5049b0304126c1f5049b21dc11d4209973e08265d382099026082610e820990e60826443820983d2082608f82098142082612682098582082611582098fc209820b4c11b02d305bc0b441f98c9607e632881f9973a07e60298bb083170afc134416b977205ae2618198826b09fc09ac16d026b30942a44131974604c610a821081832e7c060c1f50561002600480c0824b2e8c092c18b024b03e4092c19d04f903ce10e80f382d60782053c843174d02861448ba6812b0ae404ac095056900ce3f58033828e00ce01980a1976602865a080a1814e028614b80a1954e028607980a1824a02865dc80a19746028625c80a180ca0282079c14701e70874079c2cf110d029e5d082be81432e84050c1f9014309cc050c42d014302e413b4033806602865d082be80670a5c019c7e500671fac019c7ed00672a9c019cab3006700cc050c0a1014f029c079c13101e703cc5d34131853604c61348131843a04c65dc813182d604c6168813184ea07a2079c29701e71f94079c7eb01e71fb4079caa701e72acc079c0a101e72ee4079c29b01e700cc079c0f3026309a4098c27b026305ac16840f3852e03ce3f280f38fc603ce3f580f38fda03ce55380f3956603ce05080f3814e03ce01980f3973e03ce0a380f3843a03ce16780f390e203ce0798131977204c60b582f281e72ee4079c29b01e709a4079c16b01e70b44079c13d01e708ec079c1f501e70014079c12f0451029e01980a79772029e5d180a78346029e13480a7814e03ce09d82f2814f051c053c3db014f2e84053cba5014f29c4053c131014f03c4053c20b014f01fc053c03702a5028614b80a18fd602863f680a1954e02865d280a1973a028633480a1977202860b580a185e602861f780a1826a2e7a019c14700672ee4019c0a1006700cc053c16b05e502860648ba080670fbc019cbb100672e7c019c3db006707c4019cb9d00671924019c8a1006703cc019c1b700670824019cba100670284019c07f006702e4019c20b006704bc019c005006702f4019c0a700670abc019c92100670eac0194147828e2e7a14fc649176109e610a82ce826304c45d2420f841e2ee204cc099177108de13582788037006c6fb40c381860a7a0d7c759035f06bc5ce41478e4e051e0a38baa837b01d40de403f846e2e8a01dc03b007d02260448bb885c70c2c5dd42bd857a2ee2051c7bb05c5025e051809682e3139c0b8425f843a097a054cba70153210c054430b85ca0c2a187c2dd061f303c16c40a98f8202a2186c4c3061b0fbc179424384ae090e1218bb285df0bbc5d04251806e04ba10ec251043b08745d541dd977607760ee812a85070a0c16042e79ca20b9e1158e5284ef2e8413bc2bf04ed0276054809d813a0b9a185c56f026505460a88ba085fb13e417ec4e102c5073e0e782fd872e2ef20e0c1c105fb06ec17ec397039d0bbe15f824e85bf2eec16fc44105bf0bbc09541cf8a86073e23881cf8a16073e28481ce85470bf4151c20b054711b4151c471054710d40974169888205a20d3c2df034f3164151404d973a0136080804d805a0136017804d809a069e00e8bbc824b01fc07840ed824a03b20c6c1a3031b069c0c6c18d17390b8e12882e38a860b8e25e8ba282a30544171cbfb0329099613282e397ea09820fccba103f30afc0fc41df9772077e0ef82f281530b8c054c0a905cd0c261d5846c80cb0bcc032c06505a10b8609e82e184f60b820d5c55b03572a9c16840d18ab203461f280d1883a034619180d0821304240d54285894a0a120b8c4af02e3155c0b8c32502e10af625782bd8aae0b42110cba7044313e4110428f83460a3a110c16d0443070c110c22101f50a0e62182bc84af0a0c12bc2571739047e5d1811f80aa047e324811f823e08420b9ce0102e737fc0fe40e3a092038e0b980e2860f2e9c183c7c105cd0c1610a8310860701fc07842ff94e22eca154c69905510a6614c815285fb0f6c17ec43b08dd0bee3618ba6858f2ee4163c3db058f15b40cc42a983ea07ba152c42303290a6620f81e48523210c148c84905232e9c148c56f177509fe2a1827f8a8209fe273816c846b13a414c416b89722e8a085c43508e503a60b58b9e802f005c0744021846a0082061c0c30215039e11a80e681bb09fc06e4177852205da0adc29102b506ae0d58dc4853f06ac6e3401b803637820efc3fb03bd0a6e0d18ba2852f2aa414bc55b17710a4e02a8ba2810b024404240138026) (q (ReplayFast.packedGroup 6 0x50c01ec12d007b048c01ec09b007b04bc1734039934e00e65a8803981560832014cb9d0053053c014c26b00532d44014c1cd005309d4014c2b300530ad4014c1a30053013c014c039005300a401ec169007b00c401ec1cf0a8500c65ce803180fa00c603f80318a1200c6285803182da00c60ab8031808e00c6018803d80e600f6196803d8a8200f61d58294801b2e8c006cb9d001b01e4006c2e9001b003401ec143007b04b401ec123007b026c01ec03d008304bc020c047008311cc020c5f100830b54020c06100830c04020c1850083005407c400d982a0036174800d85d600365d1800d973a003603e800d80fe00360a7800d84d6003620b800d883e00360d1800d808200360a0800d8a8600365d8800d875600361cb800d88a6003614a800d82ae003616c800d91460036023800d8ada00360c2800d801a02ea020cba300832e74020c4f900831424020c5ed0083055c020c047008303e4020c1bd00830054020c031008301dc020c07300830b54020c4610a8100b609d802d94e200b65ce802d829600b6093802d825a00b608d802d824600b6097802d85ae00b60a3802d82fa00b6171802d808200b60e6802d8b6e00b65a8802d934e00b605e802d81b600b60f2802d80f600b6041802d8a8600b622d802d85f200b62b7802d974600b65d3802d83ea00b6132802d805a0406194824a81071424041c50b0107177c041cbbd01070b54041c061020101ee09d807b80f6020e2a1808388b6020e17c80838ad6020e0cf8ba280f706245d1404182fa01065ff8041825a01060918041825e010608d8041824e010613b8041859a010628480418a1601065de8041808201ee080807b80c20bca020c04100f705b403dc07b0107020c15d42e3825a0b8e09182e3825e0b8e08d82e3824e0b8e5ce82e385d20b8e5d182e386020b8e18582e38a860b8e1cb82e3977a0b8e02382e286172e8c185cb9d061713e4185c509061717b4185cbbd06170134185c2d50617011c185c07704950c060d18ba285fb142417ec3970a85092e5d1824b81f2092e01a824b82f2092e025824b872e092a16bc14b05af04b416bc12305af04bc16bc11b05af049c16bca7105af2e7416bc19505af0a8c16bc28d05af09ac16bc20b05af0eac16bc3a505af0ea416bc39705af114c16bcb5105af036c16bc56d05af2ec416bc1cd05af02f416bc27505af0b6416bc0ab05af0ba416bc2d705fb2ef417ec8a305fb040417ec18917450b7e22d82f8838315bc0e0c2df03832e8c0e0c4b9038307040c842e797460b9e25c82e78ab20bca171c0f905c7005401a42cd8a860b3622d82dc856f2e8c15bc4b9056f0b8c15bc509037706ec0c8426580a6099602a8265976209960ec81ee84072eac101cbbb1701052e0a9814b97fe052a0c8cba3032307a40c8cbcf032105ae5dc816b87de05aa0bbcb1902ef269c5a840ef857e03be077817782ee080e169820397762df20d6c14f035b09b40d6c123013505de5d58b928213080c084410784ca05da005c1ad0015005e00b810785ce041a061c0c31bbd006e00d8e12853f0b9c72f429b85ce398a14cc1ad1e2d0a260d68f1a84ff09947cd41a984ca3e72077cb9301df03bc166419f833e06a60d480be84eb2eec13ac41f04eb09d41054277977609de091827684eb07b413a427d8532065211bc21d046d0106020827d80860ada12bc39d05f9090e5d0824381920bba103c229040f048c15a40178036005e70c80168037030c00dcde7003506b612181ad976206b612b81ad835a2eca061c0c304073654101c1471b2506b610181ad835a2e72071c0e3040d09ee25b827b828209ee1d2827b85aa09ee2f5846e84ef04b413bc1ed04ef02ec13ac56d0255040e067810284e707b416c42659f2a09961d58f9284c32eac130c56f04c30a44130cba7047b204c17a420983da0b720d7c1af1749073e22982dc834f154c0d3cbb91721004e5ce8013806a004e00a80128167149416e403d829e00f600c803d807a073a051c3a50145002600481b880cb0c04032c21d00cb0bd4032cc570479001e0498007834a001e258800780e2001e272800789ce001e0398007974a001e5d980079722001e5dc800780ca001e0ef8007857a001e1798007800e02ce0d380b3841202ce13580b3935e02ce4d380b3974202ce5cf80b3903202ce1f780b3976202ce1f280b3970202ce5dd80b38ade02ce5d380b3816609860fc8261828e0bba0fccb9f03f307d40fcc0e903f303040fcc1ef03f31fa40fcc1f904c3047c130c25f005908265cf8209903208265dc820987de08265d8820996a208263f582098fda082601982099702082602f82098582082607482099776082608f82098ade082612f8209974e08265d08209816600b20d3cba1034f2ee40d3cb9f034f0bcc0d3c1df034f01940d3c265034f087c0d3cba7034f09940d3c0b3034f0974603418b834e2ec2059c81301672ecc059c0cd016702e4059c0cf01670324059c0bb01672e74059c005016719a4059c0b303172e540c5cb8103172eec0c5c3ef03172ec40c5c0f5031722840c5c14703170a540c5c3ab054502ce4d780b383ea02ce1f780b3853e06da003cb31000f2e44003c4b1000f01c4003cbb9000f0bcc003c2bd000f077c003c065000f2e94003c4e7000f2ecc003c073000f0694003c0070167) (ReplayFast.packedGroup 6 0x3e007801d842a2e8a007c00d001f05fc007c2cf001f0034007cb81001f2eec007c17f001f0b4c007c305174500365d5800d801a003e5dc8b90801b1fb4006c203001b3104006cbab001b0334006cb81001b2e44006c00d001f003c00ec21d003b2e9400eca71003b04ec00ec023003b051c00ec065003b0bd400ec261003b210c00ec01d004b1fa412f401d8296007600e80258332009622b8025825e009617c802583ba009601b8025804e0352011c69d00471a4c011c00d00472e94011ca7100472eac011c00f0047080c011cb8100472e54011c69700470334011c023004b0094014c7e904bd0096538802582ee009605e802581b600965ce8025832a00961358025841600965a880258232009601b8025805600960908025839a00960148025806a0096012802d974600b6109802d808e00b65de802d84d200b6284802d887e00b61cb802d88de00b62c482d88053068c5d14023974a008e5388023801e008e06680238296008e3f4825e803b01b400ec06f03b9003e006800f9756003e5c8800f9702003e101800f8d26003e34e800f9882003e077800f8d2e003e5ce800f819a003e5d2800f94e2003e09d800f82ee003e05e800f81b6003e007801d828e00760be801d82de007617e801d804600760a5801d974600760d1801d807a0076016801d977a007600e8029805e00a601a80298ade00a2016cba3005b051c016c0bd005b00b4026cba7009b02a4026c1f5009b06fc026c26501f100b6285802d8ade00b6176802c808315bc0cc403d974600f602381e0805f04a4017c121005f0074017c0bb005f04bc017c03d005d008e34b8023973a008e62080238d3a008e349802380ea008e5d180238376008e5d18023817a008e5d380238152008e0fa80238346008e132802381f2008e0e48023837e055a007c69d001f1a4c007c00d001f2e94007ca71001f05dc007c0bd001f3104007c0ef001f2eac007c13b001f2e44007cb81001f2e54007c203001f1a5c007cb9d001f0334007c023001f0104007c079001f01d4007c143001d00ee08e803a801f2e8c007c0db001f0ab4007c24f001f046c007c123001f0a84007c2a7001f0aac007c1c1001f0f94007c2a3001f2e9c007c0a9001f0e5c007c7c1001f210c007c1f5001f068c007c23b001f04f4007c133001f0b54007c4f9001f142c007c555001f00c4007c1b9001f003c06b40419756010634980418d3a01061018041974a01065c08041972a010634b8041819a0b5a011c69d00471a4c011c0bd0047036c011cb9100472e54011c69700472e74011c0cd0047052c011c14f0047082c011cba30047008c020c14100830fbc020c3a500830a2c020c27b0083014c020c4f900831424020c189008311bc020c071008303e4020c4410379008e5d880239746008e03f80238d3a008e3498023817a008e62080238276008e34b8023973a008e066802383b2008e3f480238346008e078802383c2008e08f8023910e008e00f8023804601060f7804183f201063638041974e010611180ae8063016c018c56b017d00b616f854280530bec132400d801a00a65d2802994e200a6014802d8fd2097a014cc4100530034014cbab005300a4016c147005b0194016c16f005b05f4016cbff005b2e94016c13b005b29c4016c203005b1a4c016c69d005b2e04016cb91005b2e54016c697005b2e74016c0cd005b052c016c127005b04b4016c123005b04bc016cba3005b084c016c02d00630734018c5b7006300c4020cb510083269c020c0bd0083036c020c1e500830104026c04f009b0be4026c475009b15ac026c397009b2ef4026c04d00c3011c030c32900c300d4030c00f017d013e21f804f8bc2013e01e804c80830a140cf402d819a00b6016814a807b018416a40318a5600c62f18474805b04b4016c123005b04bc016c277005b15641794029975600a60068029974a00a65388029840600a634980298d3a00a65c08029972a00a634b8029819a00a616b80298fd2097a00acc1505b10036077800d84060036349800d8d3a0036620800d975600365c0800d972200365ca800d8d2e00365ce800d819a00365d2800d94e2003609d800d805a00365d1800d801a00560a38015807a005600a8029839a00a62db802996a200a64d3802980f600a601480318a8600c622d803185f200c62b78031974e00c60fa803184ca0782014c16f00532e8c014cb9d00531424014c50b0053177c0144015827200560b780159746005634b8015973a005603a801580f2005610180158d3a0056620801581de00560668015859a00561598015856a005615b80158a1200562858015831200561188015809e00565d3801582ae00560b68015808e005607c80158392005600a8031806201060c28041934e0106039804183ea010604e80418a820106170804188b6077201ec16f007b2e8c01ecb9d007b01f401ec07f007b29c401ec1db007b0b9401ec2e9007b305401ecba7007b0c0401ec03d00830504020c54300832ec4020c3970083116c020c0390083055c020c2d9008307d4020c047008304f4020c0f900830724178403d82de00f65d1803d973a00f627c803d8a1200f62f6802982ae00a6023802981f200a60de8029802a00a60c2802980ee00a6039802985aa00a62328540801b2e8c006ca71001b0034014c029007b)))) (q (q (ReplayFast.packedGroup 6 0x5d4000cff7000305b4000c0bf000305cc000c25700033834000cf6f00030264000ce7700030434000c10f000300fc000c0a9000307a4000c21100030bf4000c54300031524000c14100030044000c45b00030234000cbb100033cf4000c2dd00033d5c000c1830003076c000c05700030004007c2f5001f08ec007cbbd001f1edc007c7b9001f1ae4007c0c5001f08fc007cf35001f3d3c007cf67001f011c007c09d001f3ff4007c15b001f003c012cf63004b3d2c012cf31004b0094071c0f701c73abc14e40a9970202a65dd80a981a202a603282088093051c024cbb900932e8c024c4b900932eec024c1990093115c024c2d9009304ac024c16d009301940244039815600e60618039970200e65dc8039974600e613380398ab200e65dd8039897200e61638039807202a62c480a9806a02a605d822880732e0401cc0c300732ee401ccba30073099c01cc5590073155c01cc0ab00732eec01cc4b900730b1c01cc199007300e4054c22d01530124054c1ed015302a41514039977600e60b6803985b200e6228803881c3030c070cbb901c31564070c55701c32e8c070cb8101c32eec070cb9301c312e4070c2c701c321f4070cba501c30384071c19d01c70634071c16d01c72ecc071c42301c7095c071c27101c715ac071c04f01c7093c071c45705b1038606180e1977203862ac80e18aae03865c080e19776038613380e1973e038640980e1974e03860e380e18ade038611180e182da09ca06fcb9f01bf07c406fc12f01bf00f406fc00505510136061804d9772013625c804d84c60136179804d845201361ed804d87ca013206ec19901bb11542a140d981b20762033cbb900cf0f6c033c19900cf019c23940d79772035e0cc80d783ae035e09780d7836e035e00280d681b70c345dc40d9973e036635a80d98d2206c206ac0d504cd035e0fa80d7935e071206ac1af0209031e0ed80c681a30874068cbab01a30194068c2f5018f210c103403984ce00e60a7803980720892031c0630bb9009e013811681872e8c061cb91016502f64c48bb081672eac059c21503a902ae5d180ab972a02ae5d580ab842a0752054c52b05b101260ce804984ce012602481e8804f009c5dd4091812202a60458548802b2eec00ac16d002b00540ac405b8aae016e2c4805a80bb054c02ec05d02a1027608380dc8037006c04e40a7818637ca04ec0eb05350266063829e81070394084407b974201ee076814e80f304b41074077825a026203ac27b177101360268ba0808301045dc407392f60932038c09309e101b60a58ba080d30c3c5dd406185d605a2027c2851771013610582ee808f04540d4403f81c20a2201ec283173d00ee0c78194807301a401cc06d029d00d620b810a805f2ecc017ca71005f19a401c400f822609fa006c00f001b1a5c006cb9d001b0034017cbb3005f01f4017c0cd005f0b14017400f9756003e007803597222ee2016c147005900be0bf82a4805b108c0ca400f801e00b634b802d973a00b6006802d976600b603e802d819a00b60bf802d884600b6162819480532eac5c0400f9756003e5c0800f8d2e003e5ce800f801a003e5d9800f819a003e211800f9756003e5dd800f857e003e0e9800f825a003e091800f825e003e5ca800f873a003e23a800f81a207b2006cba3001b00a4006c00d001f003c016c17f005b0b2413c4029805200b6016802f97222ee2016c00f005b222c016c0cd005b0034016c427005b0b24016c17f005b0654016c697005b2e74016c07f005b2e94016c14f005b03bc016ca71005b2e04016cb95005b03c4016c197005b2eec016c03b005b2e8c016c1af005b0bf4016c247005b04c4016c2db0365004e0de801280570194059400f9756003e007802b97762e02007c00f00572eac014c13b02bd003e5d2800e803b00fc10b400f8052003e006800f9756003e620800f8d2e003e066800f805a003e007801d97722e42007c21d001f16ac007ca71001f109c007cbab001f00ac007c5dd001f153c007c551001f00bc007c07f001f0bdc007cb91001f0874007c5ab001f109c007cbab001f2e04007cb95001f06b4007c147001f04e4007c065001f003c00ec2b3003b0a1c00e402f833600be0a5802f80ca00be5c0827680572eac015cb9d0057174c015c4e50057137c015c02f00572e44015c21d005701fc015c2f7005716ac015cbab00572d1c015cb8100572e54015c02b006b051c01ac139006b019401ac031006b003c143402b84da00aa017c5d3005f052c017c12d005f048c017cb91005f04bc179402d801a00b62d5802d805200b6213802d81de00b65d5802d8d2e00b65ce802d819a00b6016802f834e1772016c4df005b1394016cba3005b068c016c2fd005b00b4017c02f006b05bc01ac1bd03d100be26f802f89ca00be5d1802f884e00be0a7802f823600be0de81e8805b137c016c4e5005b0bf4016cba3005b109c016c14b005b0654016c11b005b049c016c17d005b05e40f4402b8b5600ae06c802b884e00ae0ca802b840a00ae0a7802b813200ae0d6802b80fe00ae5d8802b914600ae02c802b86120a52014c2cb0019009e0718232804b037c14c40239ab2008e0768d56803b07f4018400f9776003e5d5800f828e003e007801d814e0bd2007c56f001f0104007c4570255003615f800d801a) (q (ReplayFast.packedGroup 6 0xe0648003973a000e5cf80038c92000e06680039026000e01e8003836e000e0fa8003914a000e0c98003828e086a000c00300030004008c01100372eec5c040118186004605c8011819e003a005c091042d000e06180039772000e09d80038022000e001800b8002002e061800b9746002e131800b84ba002e179800b85a2002e021800b835e002e0d2800b88ca002e042800b9726002e2a1800b8a96002e10e800b8126002e181800b80da002e037800a8023030c008cbb9002304ec00840179776005e5dc801782da005e00b801b8ad6006e05f85b6802f006c0cc40118022005e00080178186005e5dc8017974a005e5c980178aae005e001801782fe005e5cf80179746005e0ce80179702005e5dd801782da005e00b80218042008e10e80238a92008e2a180238116008e2328023809e09c2010cbbb0043051c010cbb900430634010c2f500432ecc010c257004309c4010c56b0043013c00dc457048900665dd801982da00660a38019977200662b780198082006622b801988ca006600c8158802f067400bcbbb002f2ee400bc813002f2e9c00bc56f002f010400bc457002900460088017802e2e8a008c0c30023099c008c00100232e04008cbbb00210066032854280232ee4008c5590021005e061801789722ee2008c229001f0b1c0f940039746000e001804c80172ee4005c2630017094417940038002000e06180039772000e2a98003839a000e2ab8003852e000e5d180038972000e5c980038016000e0d78003833a000e0d18003974a000e5c080039776000e0b680038006003e5a8800f84d6003e11b800f826a003e2a4800f8a86003e045800f80e2003e1d4800f89ee003e00c800f832a003e043808080172e8c005cb9300170004005c0c300172ee4005c55300170734005c55900170a5c005c0ab0017099c005cb8100172eec005cba50017000c005cb51001709ac005c00b001f00dc0a7400b84d6002e04d800b80de053a001c0ab0007024c001ca7100072ecc001c42300070e74001c1610007178c0b14001970200065dd8001818600065dc8001815600065d180018972000616380018002000e06680038172000e064800383f6000e08180038416000e5cf8003973a000e00280038006002e06d800b85a2002e0ef800b9762002e2b7800b8c92002e5d3800b9026002e01e800b836e002e0a3800b83ea002e151800b82c2002e452800b8756002e5d9800b935e002e0e2800b9682002e14a800b8cd22e92001c0c300072ee4001cba3000702ac001cb8100072eec001c4b900070b1c001c0010007040c001c00500070324001cb9d00072e7c001c0b90007082c001c1fb00070334001c2550007000c005c00b001f051c007c00f00231624008c56f002311d4008cba700230e94008cbb100231924008c0d901e9003e5cf800f8186003e0b5800f8332003e5d8800f83e203d2005c0c300172ee4005c55700170a5c005cb9f001702ac005cba300172eec005c4b900170b1c005c20b00170a8c005c4730017059c005c16100171624005cbb100172ecc005c2d900171924005c4f9001714ac005c0d7045d000e06180039702000e5dc80038002000e5cf80039776000e0fd80039026000e5d380038ade000e09582e48003030c000cbb900032e4c000cba3000312e4000cb8100032eec000c0010007036c001c28f00070b44001c2f30007098c001c25d00072e7c001cbb100072e74001c56f000715ac001c04300072e94001c1a500071924001cba7000709c4001c16d0007204c001c25700072ecc001c18d00070874001c8870007150c001c0df00071184001c465034100060618001977200065d18001970200065dd80019726000614b80018aae00062ac80018aa6000607080018002000e5d28003835e000e0ce80038346000e0b68003973a000e001800b828e002e0bf800b8092002e5cf800b8ade002e2b5800b974e002e138800b8152002e12b800b8282002e5d9800b9762002e334800b823e002e017800b9142002e07e800b813e002e0ec82a880072e8c001c0010007068c001cb9d0007030c001cbb90007155c001cb9300072e04001cbbb00070674001c16d00070904001c1af000702ac001cba50007154c001c55900070a5c001c4b900070b1c001cb9f0007002c001c589000715bc001c28d000700d4001cba700072ecc001c0bb000729c4001c18d000719a4001c003001f031c007c21d001f221c007c0a3001f150c007cbb1001f0eac007c11f001f00bc007c8a1001f03f4007c239001f0a54007c2c3001f0764007c699001f0524007c26b001f0abc007c1f5001f01ec007c097001f0294069400b9772002e25c800b8332002e16c800b88aa002e228800b81ba002e0b1800b843a002e04980d48003030c000cb9300032e04000cbb90003155c000ce1900030384000d0710003154c000d0830003009c000c55900032eec000c26700032e7c000cba5000300e4000c049000304f4000c56f000315ac000c227000302ac000c17f00033b94000ce6b0003379c000c0c300032ee4000cba300032e04000cbbb00032e4c000c4b900030b1c000c0230003039c000cd3d00032e9c000c21900030084000c0830003029c000c01b000339ec000c01700033a0c000c18100030444000c00b000305f4000c16f0003051c000c22b0003) (ReplayFast.packedGroup 6 0x794005c01500170874005c00b001f0194007c26f001f0ae4007c095001f003c008c0bf00230114008c051002305ec008c0af00230154008c6c50361002e5c0800b9776002e163800b8002002e179800b84b2002e12d800b8046002e15f800b9746002e40c800b828e002e43b800b801600460088017851a005e02e801784d6005e0bd80179766005e03f801780aa005e538801782ba005e078801796a2005e05a80178fba005e3a88017826e005e11d801783d6005e5ce8017815a005e05880178dbe005e029818a802b2e8c00ac003002b0bcc00ac199002b002400acb81002b2eec00ac2c7002b2e4c00ac04f002b2e7c00acba5002b000400ac249002b156400ac25b002b096400ac007002b2e9c00ac557002b04f400ac819002b003400ac1e1002b07a400ac055002b004400ac1b1002b017c00ac6b5002b1b1400ac015002f001400bc417002f076400bc03d176100560f28015857e005605d8015815e00560258015817e005604780158b6e07fa008cb8100232eec008c2c700230004008c2f30023096c008c02300230afc008c8190023051c008c887002321dc008c00b00230a34008c05d002309ac008cbb3002301fc008ca7100230574008c0f100232d44008c0b500231f74008c7530141002e0a3800b80ce093a003c041000f2eec5c040039722000e5d280038012000e15f800383e2000e1ed800387ca000e0f2800387de000e5d880038016000e5d180038002000e5cf80039032000e00680039726000e00880039702000e5dd8003800e000e10e8003842a000e001801580be005607a801581d20056032801585ea00565ce8015834600560b28015802a005e5d980178846005e12b801782e2005e03e8017830e005e0aa80178096005e00b8030802b0fbc00acbb1002b07c400ac001002b2e7c00ac00d002b29c400ac021002b030400ac005002b269c00ac12f002b2d4400ac1cd01a1000e1f780039762000e1f2800387b6000e0f88003857e000e0a3800380060056135801588a200562118015882e00561058015976600560818015845200565388015831a0056134801584fa00565a880158aae00562c4801580fe00560e68015802a00660ae801983ee07fa003cba3000f07c4003c3db000f0f94003c3ef000f2ec4003c2bf000f0794003cb81000f2eec003c001000f2e7c003c819000f0034003cb93000f0bf4003c11f000f0b04003c1b7000f051c003c003000f1b14003c461000f108c003c417000f082c003c061000f150c003c541000f2ecc003c103000f08a4003c0af000f13e4003c007003300d400cc27d0033007c00cc1bd0249000e0f28003857e000e0008003828e000e12180038402000e1278003973a000e00280038ea2000a008c3db00230f94008c1e500230afc008cba30023004400ccbbb170100465d38011843e004617280118ade004604a801181f6004615e81c280170004005cb9f00172064005c00d00171fac005c03300170b04005c0f5001703a4005c06d0017047c005cb9d001701f4005c2ff04bd00265d28009973e00260058009972200260008009903200265d18009804600265c080099776002600680098332002617980098082002609e8009852200262ab800984b200265d38009805e00263e080098fde00263a880098ea600265ce8009801200460c8801182f6004610a801180a6004600d8011976200465d9801194e20046010801182ee009a005cb9100170004005cb9f00172064005cba500172e8c005cb9300170034005c1f100170fbc005cbb100170044005cb8100172eec005c00b00331f0400cc84300331fbc00cc1af00331d4400ccb9d0033032400cc03f00330afc00cc01900532ecc014c07d005300b4014c05f005303cc17a40198f8200663f780198ea600660d78019977600661f78019976200665d18019973e00665388019804200660bb8019808e00660fa8019804e0066149801985a2006615e801982ca00660048019860e00661408019836a00660e1801980b600660ac801982da0066045801988aa152a005cb9f00170004005cb9300170034005cba3001707c4005cba700170124005c3e500170f6c005c819001715bc005c2d100170af4005c25b00170964005c00b0033085400cc0290033013400cc1470033006402bc05f00af06d40b2404d9746013610a804d805201365d3804d849e0136172804d88a2013611082f880930004024c25300930b440244011973e004640c8011806600460d580118582004608f8011843a004610a8010809315bc024cbbb1701011e5cf804783e2011e1f78047836e011e5d88047804207d2021cb9f0087017c021c053017900fe5d1803f973e00fe40c803f911a00fa01bc075006f2ffc01e401b9726006e211801b873a006e146801b88ea006e0a3801b8bd6006e01b801a807f017c098403d828200f607f828a8073053401cc06d0073105c05b4037843a051201acb9d006b1d4401ac66901f9009e09e80278ade009e11d802785f6009a012c025173d00be0f18ba6804f04fc5d340258562009661f81b080470a5c011caa705e500864d7807280032e8c000c0b30003000415f401b908608f2008c26100232e045dd400b9772002e2b7800b8016004610b8011970200465dd801189f2004606e806880032e8c000c0010023030c008c4b91771))) (q (q (ReplayFast.packedGroup 4 0x165d98005968600165a3800580e600160068005802200160a38005804a00162138005970200165dd8005801e0016004800589ca001626f8005806a001600e8005974e00160fa8005800a004e5c88013835e004e3a880138396004e5d1801382fa004e0b78013828e004e17e80138002004e5cf8013801a004e0f8801387b6004e2328013825e004e02f8013816e004e2a1801383ce004e285801280132e7c004c13b001308d4004cbb300130a2c004c009002b00d45d84011800600465c98011974a00460008011973e004609d8011846a00465d98011801a00460078011968e00465a28011972200462138011840a00465d88011806a001a004cba300131524004c1890011003e165800280172ec4005c3ef001700dc16a4009973e00265d18009897200262ee800980c600262a480098bbe0026108800980860b42003c427000f0224003c007001301e4004c07700130164004c0cb0013228c004c3090075001e0a7800797aa00e2001c003000f2e8c003c4b9000f2ee45c840038006001e5dc8b9080072e44001c003000f0024003c2bf000f2e8c003cba5000f0004003cb9f000f2064003c00d000f0664003c2f3000f04f4003c249000f1564003c557000f096c003c259000f001c005cba700172e04005cbbb0017013c005c2c70017) (ReplayFast.packedGroup 3 0x14003c13b000f003c003cb81000f2eec003c003000f2e44003c427000f0024003c5cd000f001c005c147001700ac005c45705e5001e00180079722001e5c080079776001e5d280078002001e5cf80078276001e2138007801e001e00680078012001e27480079766001e5a38007968a001e10280079762001e01a8006801317742d54005800600162a980059726001609d8005970200165dd8005972200160058005974600160018005972600165d28005800200165cf80058276001611a8005976600160068005801e00165a18005806a00160358005800600165c98005974a00160008005973e001609d8005846a)) (q (ReplayFast.packedGroup 1 0x14003c17f059d001600080059756001610a8ba280070004001c2c5175500065ca80018002000e5dc8b9080030004001c1d10007000c002c553000b) (ReplayFast.packedGroup 0 0x2e84000c00100072eac001c003000b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x22000000000000000100001001000000100020002000000000920100001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x22000000000000000100001001000000100020002000000000920100001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x22000000000000000100001001000000100020002000000000920100001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 44, 53, 56, 59, 97, 113, 128, 156, 168, 188, 253, 257] 0x22000000000000000100001001000000100020002000000000920100001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ false
    have hv : Q7.OrbitH7.ext p d 128 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
