import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023c4778b1)) (.fork (leaf 0x16e2644b893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdd5b324a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023c440871)) (.fork (leaf 0x1d62bc558a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x10de14426)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17e27c4781f) (leaf 0x159eac556))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf7de825a)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc0d7a2f2)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x128e4a276)) (leaf 0x1ce31c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x129822)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc738e3)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13783e)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xde13c1780f)) (.fork (leaf 0x1171a5) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1035ff260)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x122814)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x136e6627e)) (leaf 0x1de3ac658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(inc h 38 4 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722844c889) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x10c16f) (leaf 0x113e2026a)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x79072)) (.fork (leaf 0x1c22844f891) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfe5f525e)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xc7d8830e)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x130e5a27a)) (leaf 0x3d03e0780e91c832054068))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x12b8a6)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xb7d68236)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x12163b272)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622a452889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x10960b264)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x124818)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0x16625c49883) (leaf 0x13b66f4dc)) (leaf 0x3e8770ec1d63885506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 6 (by decide))⟩,(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(prev h 39 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ae27c4b817) (leaf 0x144681286))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe05b924c)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622b45282d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x110e1a268)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x5602c)) (.fork (leaf 0x14227c4e899) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc4581300)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x12ce52278)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12a8a4)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x11a804)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x1388c0)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x105e04406)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x123816)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x16224446889) (leaf 0x140850)) (leaf 0x1f63ac658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 117 [125, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d81b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe5dc4250)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba354668c5)) (.fork (leaf 0x1de2bc5382f) (leaf 0x2bd))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13683c)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x12620c09803)) (.fork (leaf 0x16629c51883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1005f93f0)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x133e604be)) (leaf 0x1da3ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f63cc758db)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf3de0258)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xbcd722e2)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x125643274)) (leaf 0x1d239c53867)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x20230440841)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x133836)) (leaf 0x1be35c63897))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x12589a)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x13e675282)) (leaf 0x1da3ac6686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(inc h 33 4 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 40 5 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e27c4b893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xdf5b724c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62bc5582b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1348b8)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14a864))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12e82c)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xc2d7e23c)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x19224444809) (leaf 0x13c848)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xea5cd252)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb1d5c2b6)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x11b62f26e)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x131832)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd1d9c244)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x14224447889) (leaf 0x137e6827e)) (leaf 0x1f63ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 16 5 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 38 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13e2744d893) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe45c124e)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac578ab)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2b5))) (.fork (.fork (leaf 0x1021c428831) (leaf 0x114e2226a)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844e891) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd619431823) (leaf 0xff5f73ec)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc9d8c240)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x132e5e27c)) (leaf 0x1de3b4758ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17e2844f88f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf1ddc256)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb9d6c236)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1021f43683d) (leaf 0x12363f272)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d22c454889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x10a60d264)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd8daa248)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x1418d2)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 3 (by decide))⟩,(up h 117 [118, 119, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 62 [64, 54, 30] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b22644b889) (leaf 0x145683504))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12781e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x111e1c268)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x6604c)) (.fork (leaf 0x14227c4e821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xfcdf225c)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc658523e)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x13d8ca)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xee5d5254)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb5d64234)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x11f637270)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x15a29416825)) (.fork (leaf 0x15229c52889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x10760740c)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd55a3246)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x13a66d4d8)) (leaf 0x3e8770eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 31 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(prev h 39 4 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b62744d88b) (leaf 0x1458da))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xe75c7250)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b235c6a8d3)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11762744c)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1025fd260)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xcdd94242)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x134e624c2)) (leaf 0x1de3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x10ea1b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x149862))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xf5de4258)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x11d88a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x126e46274)) (leaf 0x1ee3bc73867)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762b45588b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10ce12422)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xdc5b124a)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x142854)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(prev h 37 7 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 7 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12681c)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x10e615428)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf8dea25a)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11e80c)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x13224444809) (leaf 0x129e4c276)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe95cb252)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11a62d26e)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda19431845) (leaf 0x103e00260)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0xd0d9a244)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x10d18f) (leaf 0x13766727e)) (leaf 0x1de3ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(bitC h 6 1 0 (by decide)),(inc h 38 5 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2c45782f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1021c436851) (leaf 0x11462126a)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844e899) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfedf63ea)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x120810)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x13e84c)) (leaf 0x1de3b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x14227c4b88f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xf0dda256)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xb8d6a236)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x12263d272)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22a452889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x109e0c264)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xd7da8248)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x13be704de)) (leaf 0x3e8770ec1d6388650aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1422644b889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe0dba24c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15687c))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x11161b268)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x5a034)) (.fork (leaf 0x1822844f89d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xfbdf03de)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11f80e)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x15623445883) (leaf 0x12de54278)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xed5d3254)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xb4d62234)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x11e635270)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x106e06262)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xd45a1246)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x16228448889) (leaf 0x139e6c280)) (leaf 0x1f63ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 35 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 31 4 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 3 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62744d893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb215429845) (leaf 0xe65c5388)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1de2fc5782f) (leaf 0x63e))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x116e2626c)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x18620c21803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1308b0)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x121892)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x1346614c0)) (leaf 0x1f63b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf4de2258)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xbdd742e6)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x125e44274)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10c611266)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xdbdb024a)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x13f677282)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(finish h)⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(prev h 37 6 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 5 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xdfdb824c)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3345688d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x110619268)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfadee25c)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc357f2fc)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x19226444809) (leaf 0x12be50278)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14685c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xeb5cf252)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb2d5e2ba)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x11c63126e)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x105603262)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xd259d338)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x13866927e)) (leaf 0x1d638c6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 16 7 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 38 7 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe615429813) (leaf 0x128820)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2bc5382f) (leaf 0x2b9))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x11562326a)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16629451883) (leaf 0x14c868))) (.fork (.fork (leaf 0xe619431823) (leaf 0xffdf83ee)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xcad8e240)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x13365f4bc)) (leaf 0x1f63b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe3ec758db)) (.fork (leaf 0x14227c4781f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12c828)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xbbd702de)) (leaf 0x360300588ae1582a048030)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a8c4)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b4558a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10ae0e264)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xd9dac248)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x13de74282)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 4 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 3 3 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1722644a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15787e))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x1358ba)) (leaf 0x3b03e0700d91a83204c058)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x6a054)) (.fork (leaf 0x1c22844f899) (leaf 0x14b866))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12f82e)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc758723e)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x12fe5827a)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023e4748d9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14785e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xeedd63aa)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xb6d66234)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x139842)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xde19c17827)) (.fork (leaf 0x1722a453889) (leaf 0x150870))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1328b4)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xd5da4346)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x13625449883) (leaf 0x13ae6e4da)) (leaf 0x3e8770ec1d63285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(prev h 39 5 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17627c4d893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe7dc8250)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11862926c)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x19222424809)) (.fork (leaf 0x16a2b452825) (leaf 0x14d86a))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x102dfe260)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xced96242)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x13f8ce)) (leaf 0x1f63bc758ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12d8aa)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xbfd782ee)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x13b8c6)) (leaf 0x1de39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xea1cc32863)) (.fork (leaf 0x1d62b45588b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x10d613424)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdcdb224a)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x3283505a09812a24842014) (leaf 0x140e7a284)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 15 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 41 3 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023c4768b1)) (.fork (leaf 0x16e27c4c897) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdd5b3364)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023e440879)) (.fork (leaf 0x1762bc5588b) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x10e615266)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf85e925a)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xc157b2f4)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x12964b276)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1298a2)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63cc758e3)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1378be)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xba1540e815)) (.fork (leaf 0x15e2a4538a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xea1b432863) (leaf 0x1035ff3fc)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x122894)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x136e664ca)) (leaf 0x1de3ac6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 38 4 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22844c889) (leaf 0x144858))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe35bf37c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622bc558a7) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x113e2043e)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844e899) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfedf625e)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xc8589310)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x13165b27a)) (leaf 0x1101e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4d897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xf05d9256)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xb8569236)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x121e3c272)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722a452889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x10960b414)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x124898)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x13be70280)) (leaf 0x3e8770ec1d63886506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 36 7 (by decide))⟩,(bitC h 51 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(inc h 39 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f63cc71873)) (.fork (leaf 0x13225c4a889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe05b9370)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1da2c45682d) (leaf 0x185703604))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x110e1a432)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x5702e)) (.fork (leaf 0x14227c4e891) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xfbdf025c)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc4d82302)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x13623445883) (leaf 0x12d653278)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xecdd2254)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb4561234)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x11de34270)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x106605262)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x123896)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x1408d0)) (leaf 0x1f63ac6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1762744d893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe65c5250)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2bf))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x1368bc)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x14620c11803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x130830)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x121812)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x13466127c)) (leaf 0x1f63b4758ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e27c4d897) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf45e1258)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbd5732e4)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x125643484)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xea1942a845)) (.fork (leaf 0x15e2b45582b) (leaf 0x152874))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1338b6)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xdb5af24a)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x13ee76282)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 15 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 37 6 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(prev h 33 4 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 40 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xdf5b736c)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x10fe18268)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x85)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12e8ac)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc357f23c)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x15226444809) (leaf 0x13c8c8)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744d895) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xeadce252)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb255d2b8)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x11be3026e)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1318b2)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xd1d9c336)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x16224447889) (leaf 0x137e684ce)) (leaf 0x1f63ac7186b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 16 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 38 6 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x148689510))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe45c1380)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x15e2ac5382f) (leaf 0x2b7))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114e22442)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14e29451883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe619431843) (leaf 0xffdf825e)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x13365f27c)) (leaf 0x1de3b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1be2844f88f) (leaf 0x148860))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf25dd256)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xba56d236)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1021f42e83d) (leaf 0x13a844)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d22e454889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10a60d418)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xd95ab248)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x13d673282)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 4 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 40 3 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e634c59873)) (.fork (leaf 0x1422644a889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe25bd24e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x111e1c436)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x6704e)) (.fork (leaf 0x1822844f899) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfcdf23e2)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc6d8623e)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x12f65727a)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xee5d53a8)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb6565234)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x11fe38270)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a453889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x132834)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xd5da4246)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x13ae6e280)) (leaf 0x3e8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 36 3 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 31 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 5 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe75c738c)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6b8d3)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x117e2826c)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x15222414809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1025fd3f8)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xce595242)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x13f84e)) (leaf 0x1f63bc758cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12d82a)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xbf57723a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x13b846)) (leaf 0x1de39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x20238440861)) (.fork (leaf 0x1d62ec568ab) (leaf 0x153876))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x10d613266)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdc5b1360)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x1428d4)) (leaf 0x1de3ac738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 117 [119, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14267d284))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xdedb624c)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x134838)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf95eb25a)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x11e88c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x15224444809) (leaf 0x12a64d276)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17627c4d81b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe9dcc252)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb155b2b4)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x11ae2e26e)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x103e003fe)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xd159b244)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x1376674cc)) (leaf 0x1f63ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(prev h 38 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x147e88288))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe3dc037e)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1622bc4782f) (leaf 0x2b3))) (.fork (.fork (leaf 0x1021c436831) (leaf 0x114621440)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844e891) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xd619431843) (leaf 0xff5f725e)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x120890)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x13e8cc)) (leaf 0x1f63bc768eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3ec758db)) (.fork (leaf 0x17e2844f897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xf15db256)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xb956b236)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x122e3e272)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722c454889) (leaf 0x151872))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x109e0c416)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xd85a9248)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x141852)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f63cc69873)) (.fork (leaf 0x1722644b889) (leaf 0x145683286))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe0dba372)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x11161b434)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x5b036)) (.fork (leaf 0x1c22844f89d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xfc5f13e0)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11f88e)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x13d84a)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xeddd4254)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xb5563234)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x11ee36270)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xda19416825)) (.fork (leaf 0x1ce2dc53827) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x107607262)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xd4da2246)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x13a66d280)) (leaf 0x1d632c5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 4 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe6dc6250)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63ac6d8cb)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x11762726c)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x12222408809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x101dfc260)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcd593242)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x134e6227c)) (leaf 0x1da3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf55e3258)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x11d80a)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x126645274)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x10ce12266)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x13f6774ec)) (leaf 0x1e23bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 37 7 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(prev h 40 7 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f63d479873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x143856))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xdfdb836e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622b45582d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x110619430)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc3d802fe)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x12c651278)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2744d895) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12a824)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xb355f2bc)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x138840)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x105e04262)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd2d9e33a)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x14224446889) (leaf 0x1386694d0)) (leaf 0x1d638c5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 38 7 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1288a0)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x15e29c4782f) (leaf 0x2bb))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x115623444)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11620c05803)) (.fork (leaf 0x15629c51883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1005f925e)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xcb58f240)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x133e6027c)) (leaf 0x1da3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1be2fc5089f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12c8a8)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbc5712e0)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x124e42274)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x10ae0e41a)) (leaf 0x1ee37c6b8c7))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x12581a)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x13de744e6)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 22 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 3 4 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 33 3 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(prev h 40 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22644a889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe2dbe37a)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1578fe))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x11361f26a)) (leaf 0x1101d9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x72064)) (.fork (leaf 0x1822844f891) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12f8ae)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc758730c)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13065927a)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023e4748b9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1478de))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x12b826)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x11b806)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1398c2)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22a453889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x108e0a264)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xd65a5348)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x13b66f280)) (leaf 0x3b8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 28 3 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(inc h 39 6 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b627c4d893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xba15422815) (leaf 0xe7dc838e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de3ac738e3)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x118e2a26c)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x13a2340e80d)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x102dfe3fa)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcf597242)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x13e23c4580f) (leaf 0x13666527e)) (leaf 0x1f63bc7586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf75e725a)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xc05792f0)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x128649276)) (leaf 0x1ee39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xee1cc33863)) (.fork (leaf 0x1762bc558a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x10de14266)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0xdcdb2362)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x117195) (leaf 0x14167b284)) (leaf 0x1fe3bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 71 [69, 79, 7] (by decide)),(inc h 38 3 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(bitC h 9 1 5 (by decide)),(inc h 41 4 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13c43f24423825e145a210c6c50419107e3048894883b04840bb82128837115c48e8454883304941094417907a211c45642d1859e23cc168441583b6084a0b6cb0702da2c221e3c3c711390cf619e88a08827190c34843ff91220ec43f78516809b01341fd889c87fb22441d7854b0a3d0fe637981cb0df10fa644b884f0b790f8e11d8583097212ca1f0c55d0ac60f121efc4cf0a710f7611d84b909ee12ca1ecc6550de50f5e37d89330df10f5642586b10de50f4e38288410de90f46301860b11590f3e3b2876704190f3637d89330df10abe15783cb86c20ce21b1c36310b2225a1e2c70307890f26117823104150f1e1cc86d7078b1c1c10943c3899e1d9c25943a58a86249429e439d907220c41a0439b8d5e1acc1064399913a1b4c0e886d6872f089c111820a872b08b4115820a8727349469a431d863a2da21c8c31d16cd0e3e18e8b64871b0c745b1438b863a2d82139c27314f10e261398a76870f09cc53a438584e629ca1c1c27314e10a5e14b8a6a87030a5c534437f852e299a1bec29714c90dee14b8a6285330a6452643798532292a1bac29914910dce14c8a4686e30a64522436f801628f21b5c2c513d50da616289e886cf0b144f34365858a27921aec29513910a6e14d89b886a70a6c4db42b1856226aa16ac2b113510a464cd82d50522263219ac2d513110cce44586488657222c25f432989921502193c54709761472192c49f094222b2191cb7b0cae2df218ecb5d00022d7a18bca4f097a2942185c5cb0b9a173c2e88213060b1a8c35388ac85c7012402142e18ed21dac10642d99382270c159c3f911290a66520823b14850a5e52f8a6109a90a4e52788d914a10a1653d8a7d01a7034c44884f284e729b411f8a6e84b328bc51688d3140902360468a188017002c5148a1904be002c16182c5145209644ed89eb13fa002c1628295145209645158a11142628144fc89e905b2276212fc9ef11a227c212cca1913a2231c4e9400b85c209cc16289ed0586277c15989cf053626fc14c825f050a0a4c14b8259001634cc698894e8017002c4ae425984b225aa14bc29712e90a4e1498982850b0a144c9425f84be268a14cc299136109ce16282c3052a0a6c1588a01140627c44f589db13ba274c4e589b913560b8c1488273131626344c3897b013e25e2171c99b08e2265a170c2c505860a5450a8a17140a0b5c4fe89eb13ba0b664e489c1118a270a16bca0513de23344f842d585aa25dc10c897885ab09cc4bd42c593c208f44f142c3852a0acc4e6429585860b1414a829104e626744cf8997131626344c3897b013a25e2162c2b113590b0e14d89ba85670acc1588299135d0ace14d89bc8563269400189a6853726cc11a89b48533097c14a89a084bf0a1412f8990850b0a4c142898085270a5c1498972852f0a5c14c8d311a5e253214cc00b12b50a5e12c8968852b097c148898e84bf0a1412f897e850b0a4c142897085270a4c14a8d2f1a5a252a14ac00b12b10a4e12c89668523097c139897c84bf0a1412f896e850b0a141488d2d1a562522148c00b12ad0a1612c896484e7097c4b68273050a34a46938944850b002c4a9427384b2258212fc25f04e634ac694894684e7002c4aa425f92c60966446895e801722244a840098012241c00542578012241400542538012240c005424f801224040054243801223ec0054007801223c40054005800a22f4003423f800a22ec003423d800a22e40034003800a22dc0034001800222d4001423b800222cc0014235800222c40014219800222bc0014213911e222c4544211911a2224453420d9116223c452420b911222344514209910a002a103c881001507d643f800a83e721f400541f190be002a0f7c85d001507b6402800a83d7200c00541e59002002a0eec7570015076e335800683af19a400341d58cce001a0e9c665000d07463318006839f198400341cd8cbe001a0e5c65d000d072632d80068383196400341b98c72000a0d6c62f001506162758006830313a4003417f89ce001a0bec4e5000d05de271800682e31384003416789be001a0b2c4dd000d056626d8006826b136400341338962000a098c4af000504be25580028253109400341258846001a090c421000d047e20e8006823b106c003411b8832001a08cc417000d045e20a80068223104c003410f87c6000a080c3e1000503f61ef800281f70f7400140f987b2001a07bc3d7000d03ce1ea800681e30f4c00340ed87a2001a075c3cf000d03261e68006817b0f2c00340bb8792001a058c3c7000d02b61cd800281570e6400140a3872e000a04fc393000502761c880028137001c1c780048133001c1c68004812f001c1c580048123001c1c480048113001c1c38004810b001c1c280048103000c1c1800080e3000c1c0800080db000c1bf800080bb000c1be800080b7000c1bd800080b3000c1bc800080af0dd4004405586e60022029c3710011012e1b78008808b0dac004404186ce002201fc365001100f6191800880770a5c0044039852a0022018c293001100be0e5800880530724004402380b20012010c03b0009007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x76236bc6d711390f6e00183da8eb7090c3ad46998d32226234bc69711310b2e165889e903f08ec0504247848e2272126c24d1139207611a8042804b086401242d385a6227a164c2c9113d0b3e167889e859b0b3444f40bf847e02fa086c10d1121041e08388908217042c44844b3847612ca28dc51b1121145628a88908a3b1474448468f8d1e226228bc51711211a463488898901b095c44146958d2a2262405c8211141202641288a08f5f002444345ad903a22821f2c5ad11290ed641388a086ef208c4504375903e228219dc33b11410d9e11a83e4856300241bb425f912213c43f7851a805700ac44c83b5112101961ba8065146e28b424c8a2e80cb1ebc1b38a1904be0d9c50c87af00ca0ac450589f306ca1b4c16c835305aa1c7c19a8985117e261a12fca051412097c158406593de01944f8480783620652402cc230bd230920fcc89507ee20c425e85ac820b0414448407383f20804105406f80e601bc10548038bfa0fdc22d480185061ccc13744bf876212fa3fecab30a9e2ad2154c2a904151f5e00483768653151c19447c5874a05642a582128f831fec3dec7e1126a1f6238fc71f13310d9e1b38a2086a30d4467c47b786a233da3d7c36714450b6616c89c48da71b4c4ea46938d2622623d5ccd30ffa33523d4cb070ba62c223d1c895112e17342da81350b891e8644a88ad0eae17442d8470998461c2461247978ab604ec109876f800a08423b5cb43036a2d023b2cb15162e2c1c5848afb11da2bca2dec5bd112d1d6613588cb04e90c5618a889a8eaf20bc41588ac8eab1c1438088ac8e5b1ac435a83cb87962282313c34f059513de13c828904e9118e44b840f07d1112e18980c705f10e7e33b83a90d210dbe27b84fd041906d60da8627112d0da60cd818c86bb066c0c682d7829a052c105428f851a0a3c2078482858b134c29c42c38ff60f7a14cc89901d603dc347429784aa1c2444e4217842e226a14ac50b0a1a0832149c219073d09ce28385010419088644b84cb0b9a1702046cbd104422f4a005c2930e5a09cc14b829b14ba0a641b4835d00160a5416182c5147a28b451f89ef05ae02344f88a2f0896270a046c9c913ba02344f88a2f08c6274a046c9eb13b227a44ff8a11011a28921aec35d13f20dbc12c8a0c86d30dbc12c83691422289c0058a3e8e5b0a14543429395362a643968a8905262a2a396c29b14b20e041c48379850a2a1214dc3790e5a0d9c513829b06d2284a396ca3b06ce288450c8a39145e235451643678536283c50682d705630a444fa429b85220d744fd429186ce1cb43aa829b05621c7c148475585b2271a396c6d313ad1c7e4cb83c113291c765a7800716a11c565c4800517151c4644d8b9703fe2e6236fcc5d0ea6317a240ccc90c26332a1a8c89f090233d41a88cf28903120445046db9a2a095c68b436b9a3a002468f436986ba27fc1b586d30586276a1aec3690db60b641ae46db93b21b4e4e8841113a51b4611e82108d9f0eac28f46cd899214fa35bc7410e7a22b2355c35110160d0a342c1d7042516ee2d9889485cf32b41738cae82d3135420885bb02d119e6214842b041919ae1ef820c8cd3225441885ae8ccf22540b281350b5d199644a80f9042605c40bf85ae8cc714f40ac80f904251986368889c8b5716ac44a465f827a22aa0acc53902b214f22efcb071612177c44a416b82d6225a32ec7db12521f8a1a8c351113d0cfe19f88a08cb7187424146599142212c3ae881c8a331464448464f826a05c429d4639890e18e4325c4930425192644f8301054e0b2a181c2fd060622aa31dc6a10d56084a31cc487022e120a31bc18d032a23bc2fb46358da62272318c34f054a0d12317c3c50db118ae2ab88ac8c271fc444c4513836e0426061818e8207144c08488e1020505d658381751611159e1f684568ac7159c2b188ac8c231e643c988ac8c0710bc398448199e633d42408833113917ae2a0890f0a7d17a638c87130425171e3c887971159165e210881c8b2b1d843af820c842b085444d459195722b3a276c4ed07bd15be32282128adb212c36286550ad71bf448c86f68acb1b6c44e44d9853e1362227c6550419108e41f844e85d30ba445541318262108a2b0c4cf0f05149e34e8526823b044408e84888abb33741278cde8a8723a40c6441582361052224c1af089114c632a87828a5732b4657879d0f3e084a293c4970eb5148610986450db5143e3a683d689e709bc47b826a89d713c43ef44e997ea302a273cc6b048631b226fccff09bd139647c834089c7171c44b44e1854a0cea26bc6bf0d9209aa25ac4b509ae1e2223ec47d1a11137e23e8d068493092444e44dd89da133c1f144db8c4618743158449112d13661a783428917122c24444d79132074c0eb868e897f18042168458896b22640e081c90d1d122e487848a829f225c0a784b1112912be4488601095d078e0f1889e896317342e344af89f612b6448851902e2145a255c42907c9129644d8313042d11a63a4873904d9092e42a846884930924479824a894715242a044a18fbe250c3ee449f8a92153445642e5995a0b94657448199e60d5c67a447f8e2a22b223ecd0304a6341223dc4d30f0511a626985bc88431b1c210445390d6221a228c483123a1212227c849115911362c7858d041911260a1818a884b) (ReplayFast.packedGroup 6 0x227414687531142050c44a8897081e0a3c24480bb10aa15ba08ec89d078a0472481c449112e103c1478489017615be44b86f91206170a08ec3c70aca04742b749058332069c0c849038b9a0f120a7c4c7029d240644b84d3081e21542de483989aa1e0a1abc83906ae227247dc3e5023e16ea469c49107e2116a034c8d3112d019e0338069041523e610684ff052523de26585c490bb050c42e41079122041c46b810c91e30c3444d48ef874e0a4a27fc50309fe0832066c0cd041513e627c84f50419237e1d4829291bb0464090848891b70fcc248845a8963225c26584b091b317ec27d85f691ab22741fa85b102521b5a469c4030b9e234627189270b852176035885c910b04fc05042a9854e0aa2062c02700d2031401244d989b22282441c5f70286186c44b48618292051c105485f83be0762059c0b3103d0ade15b82b5041521760d7819b018606521abc357113d216e21e8366850f0a1c3a2889c90a7080c102820a909315dc44a473b8e762262323c64711311a863508898908b32346514843991a327a1c6cc7f18a60e3241fcc29187920f65ff8c1890772ffc609483397ae2fb2191c323178120b65d58bc08e232eac5e3435386a61c4238ec71d0e211fce5868b208f2f130457b476b95c22bda38acae115f90e0e1c18ace850b0a1455446df951e2aa236dc285154518b65478aa28c1718b43058861190118b636f8c8e8c17182c1c6885f18a9182e305885d187d182e305885b1855182e30588531829182e1c5884918010e2e1be884517dd0df61be876b17b10df6191871517850c8e191835306fa0e2c5b9432386462eb21a9c60b06a6210c59c460b8aba20fc591455d8a4e20f45874527898220ec57c44c1898220cc57144c1870620b4568438386f60e0c55d437b850a0dec55242e3846a00441ca82e2850b0dc41428a9084871cfc12185268957155409b879689031b1c1f582350b0a102c25542578c16095c3a087f3106e220a0e3c62d098107160e381c485230a4444242d98522287416c86db14690dc614883710aba287a1a8c48106a121f6240887c90f321e443e48cd995632ea465cca91975231e6558cb8918b32a465c48c1990e326a45fcc87193122f662483909177308461b48b9983e30da45bcc21186922d660f8c3491672fd460648b197ee302a457cbcd17c522a65e78be2914f2f3c5f248a5870e2eda18ecb2d0639228e597831c91272c1458c488f96062c62446cb051635222e56b8aec91132b645774335866a2b1a443c3351589002e562800b155d221650e83708523221414889f6910b27cc505436b9a1a0daa440cd0b06d50e266868d108703342c688406580ca2ab21bcc06515550cd6032800b15610a6e19a8a9280cb22041bc83890702019414d8a5a91030cd454b487f866a2a521b5cd0f06d511f6680847c86a333c41a8487d99de0d423dbcced0f6d21ee67587b68903331c2404879998a120238fccc30e3d218e660871e8da732fc36946df90c231f21c8cc5b07210e3e62c838e89cf315c27386df18c9139e2738c7290c3217c4308c510dbe3182430c4e718dd217e61d885d984e216e608885397fa21265f5884597aa1dae5df871586462ea21c3cb79070d0e165bb838486ff2dd41bf471196e20df2191c38b0e221c545b7832316fd1c5638a8b8c8e231c445cd431d967e0c721b9cb3d06e50d9659d83648e3b2cdc1a9438b90860e2c38e8b350ed62d1238ec71d16a5210e58f883f961620f657a883b95be20ce566882d956e0e0e550837b850a2a321b8ca3305b10a1636d828507060dec5298a3106e10a161428a7e8db7286c2aec9f3140d0b564c382d48727261416a436b87260dac36d8d1a86d70dac69143938726157436d8d188abb0dac69044818aba336c2408cd08abb1574672471f8e3e33642408cce8e3f157467146d38da6335c2408ccc8da71574670439187221b7c634439189ce31da1c7c38f0dbe319a1c7c4e718e90e361c686df18c50e362738c70870f0e1c1c68323170d0e3638a8b94870f1c445d14385870a0e1c1918b84870f1c545c943858e222e821bfc37f070a0c8c5c143858e2a2e421bfc711173d0df61be837f06462e021bfc715171d0df63888b9c863b0c741be876b16990df638e8b5a86e70e441b9876b16950dce38e8b5886cb0e3c1b2876b16910d9638e8b5686a70e341a9876b168d0d4e38e8b54866b0cd41c3806514ae0dfa19ac28515050b6616c838506fa0dcc52a42d9850a2a0216ac3650da60b641a982d5066a1c7a315c7050e0218ac1e240a18476036405980a08e4303441b446cd8a8e1b32367c25710ca220a229c7530e4209c2151c23b05460294050405f9122152c3674043846a017c0288042816b08ec06b80b50141002600484528acf10cc2b34827846a12aa0a7c143029d0c9e1938890838706d40e143c384760f0a157c2af11412096517849914591d9e22c891308bd16d60c688e3032116ce44a85b5122a16ca1a0c341114104c6098889085a30b4444f44dd8ece1372411c34111410ce619c88a086870d0c45045c58b8a225a2e0c5c1112d16c62d888948b5f16bc44a48218b6a22522e1c5c3112d16fe2df88968c67001c319451f8a3e2242122c245113918f6000863c8cdb0014336436d84ae0db2213c23d084d1b6636c889c8dab1b5444e41d98002))) (q (ReplayFast.packedGroup 6 0x8324c0cc1b18611b9637286d692ff2f7c64a8bf3190a301c1c78c1b186231124bcca510152293a331c091010a0324331495991320a1c13f889d00d616d44bc840b12f5253e06e818a922f053c02688a100d6050c44b88991136258c4b6827f050e1d6444e8753051a103c4ad856f0d26245c14687531142050c44b840f12b615bc34b864712da241c44888550de607a406282d6922f0eec24280f30f671ecc3d3853c818b00d406241e983d207622b7c0eb0162121228ac89112fa14520a7c8950ade053c19c833b11420d8c035889b12c62264143827f113a0d5c29089570796132419d835712461fec2a08181122e1e2a2b7c14f067601ac44d896311320a1c13f889d114216d40d0819b112a22441ab85210fde253a0a7c06b1136258c44c828704fe228444a814e81fb09fc136404d809a2252047c51701da1472026c89900d6023c2b789591136258c143827f04f60a0407e875304d607ec0fe81f711420ce41b1833b06ae227407d8923009a241c2a580c907490136450833906c60cec1ab889d01f622441b480cb04160ce4448896b00a6248c19d889d06ae00fc44c84750ea224044828161115620743fd83a5049e01343ee855713021b5a07ec06b1136258c13f889d11320a1c4ac833911420d8c2b78089011e257c07e897b0b6a06340c8850912fe0ce4029850900d6258c13f889d050209ec3908339067600fc4508363081e11c444b890511561fec3e083a5049e1ebc3ee85390fd61ddc31586fc93031fac3aa40fb8b6a06840cd897b112208d407e80fb04160f9406b84bd0892207c26a85bc92ff22441d787ef0a96097e12f897d924214624bdc8990342066c44883af0fde241c07880f90c860dbc28c495f91321be438289791246257c4bd81b1112e134c2de497b832225ac0d08891075e1fbc2a5851892bf0eec4af848492f322642da81a1033622441d787ef120e03e44ad8519036e034c0c54977992a25d66528cb492b322840a18897081e01ac4ba88a1028615bc44c806b1136258c143896d0eb20a344ac4975913a09fc4b1889a92e70a343ac4971852e08424b7c87910c611f443d838109be22024acc75312b6225c42a86f90e0a0eec4ac895d8ffe1eba16ec2dd1155256e06480f70909256644c848501d61a4c3f3895c8a27066c289456f8ade226a4a6c5cf042515be035896304fe22640358963050e228444e894d0ade1d4c13581fd03ee0b5c19d85b506ae06840cd895b0a4125360358963129a22444ac89648adf2274450896f10ba225c42a856e92df227444c806b12c60a1c45088910fde25bc0a18897113a21542b7496f867616d41ab81a1129e14824b6c1fd03ee0b5a4a6c8a1050e053c035872106d21424143833b06ae14844a6889c92cb1fbc27887fb0fb9258e13888f504d92566450806b03f609b4143814f06760d5c29085470992248c3fd854092a72b9457d45158a2a146c0d080d3031d241e44c83af0fde216634989310d290fee1f78366811f01ac04783fb04fe09b447a889a8833103c37c83f90832122208ec1350b65023e08e808f1135053e0a18897113a21640a1814f112d21664ab8521078a245436c864504261aae2e784070b85053e42c891b0d56053c29043fd87d60d9a1fdc06b04fe09c2047c1fd03ee07ec48388f500d609c444a8899050e01ac0fe88a103ee0b5c0fd895312b2023c0db85b5031606840cd88910fde034c4b4408f91320a1c45082d712462564048808506760d5c19c83bb12c2023c0d8819103361fec4b2408f913a0d8c16b8897081e16f42e184cf12c60fec2d1859f07fa0da40cd80cb0322082c047881c92c7227449389630c69241e44a889d11321d0c45082d706760d5c1fb896d113a1d0c44f89031122228416b833906c60cec4b780770416241c06580a50326207c0ae895692df0cec44e8743120e16d41ab889d0e86241c4a68509031925b629083ad092611724b5c18b11c206424b4c3af0d26259e07c851892cb1f1444849638c8608324b0c3a30525257e1dd889901d603cc07b853d0d261fdc3ff895d8fd60c924acc33b06ae2274450833906c614844ac85b50342066c4adc8910fde253a4acc92312ae06c40c8819b0ff60ca44484957912e131c2e685c492ab06140b385c492a70cec1ab8899050e01ac44e88a112a616d40d0819b11221fbc4a78521075e1a4c06480f712a1254e44c806b1246254c1dd89551232123407983a492ab0eec24380f30749254e19d8357050e22744a6852092a3123448c8486929f224425d85b30b9a05fc44b851d01a61122078c69101e21a624a6c9170f81148644e83c7078a0fd4290456f912e103c2b7494b875a124c22e4949878a084c32286d8928f12442028488829f050c0a78896928b0c04225492788160d9a184c30905f1240e3a183b11205241e44e83f706ae183c1cc845b0b620f94249841c92070fdc3048456823b2264450889b00d61d641368753051a0a1c13f889d128a241c19c8363023a16d40cd889511221fbc49f8927120525160358899114225140a18900928b25143f787fb08492516448872106d214243e0492781ba034c3ee411d9132241c19d828d0ea601ac44a8357023a248e278850906d2224208ec93f113a245c08e891f877614f40798486922f225449f815909920ef42a0859502e205fc1f785ae920f) (q (ReplayFast.packedGroup 6 0x36c10542f185e2184c25049df80ee01e415449dd8856141c14946b9913a083435c86430c690396215850711dd038e07180e50415276e3b28adb15c918e604883bb0c7117662ee85d9042524c630e85050bed1aee36a89310dad1ae635c86bb04192766065836893af28bc24c8a2c93ab27bc21889f093a703744e8c1af0325273e38381170df12736304851693970b5418b837b0b221ff21d0c3b707420a4a4e4cbbd17c2271e5e289c5974a2eba4e0cbdd174a20b24dfc47d10f6137c4e045bf8b7e24b42de42878c36162414345798af22252443c5cf080617020f2c1e503da1e2a19ac317110e271454e895f137e0cd24e2c3790669257e0298a88872731e43b18c7a862f227c5278a5107260c5c44a43938152224216ac89905aa0ecc1c942df85be257c44e49c3989e1d2462649c19a260daa4dfc29b00c925264a4889c881310fc20483669353018406789a8839f22641d4839f039e1a4a4dec0d113770c3417c49b98ffa2a2a4dbc06b01f926d60e481d50df5144e030851293670834139844388860ef414949b18c7e194431e41cd839a1e2a13bc27f04ed26be21f8443041926b60ea81c90de92576436895c84bf22442a584f104bd26ae106859509a20f72355c6ab112d26a601989a4934f2244106836f0972023a4d2c0270049268e05e80f30909027e25c8516813b027c04e84829343122405d8482933f228442787a6933b124c1d6894b1223244422c499b892a125c456499991321a7c3f386989227227432383f70c6915964898564861f0c3c17c49978812209a4cac6090762106a212c7ef08491f3e3ea87cf0b591fc644c87f10d25264e24a860508bd26460ef8988931f1a4c0e78690931b0ecc1d880250a8f033c44844c3912213c42a3403f841a09cc261803e9317183c304818f018622420bbc3e502ee16c24c4c1e703b11d263a488989307059429d41cd839a1e0a24ec3470689126e24e849b115907d60fa869892fb086c108497b86c20d122a3c8910a8e12ec193890d0a3d256617d88aa929f06bc4a749218a8e084a320c40f0de516be65388cd12de15be65a8cb705ca327465044238c8218f21aacca119610b661aa836c852322542d789210b610a1e20485bc84b30a4412c82d8801701ac0058963113504b65d78bc480a72acc0968ab4801709fc44e800b00a620c444a42098c561d6c45640fb878a15ac1eb865301f506861e2856a81f710141094053912a1fec211806b0ade09fc44c828700a6248c44e800b0eba212c414886b10ca03ec0ac853d12b2156431583f70dad00fe170803e82e313243c581810a8103ee425827f113a22641dd83bd12b213242a0818102fe05c43c786690786195407d4053913a22642da81af130606840c58891112a037c3f780530412259e1d78967120d014e44a88910342014c25d817f0a391ee638384050df11b3e6488ca0823f225444e811f07ea19a2211c27f113a002c21188311129108e44b898911320a1c13f889d0ade01ac00584230ff61b3a28dc97d0a351b961c088808d9f01ac49188970d470b1426986e48ccb2acc2ad8ab48847024404288990b6a06840cd897b112a22441f783af0fde241c2d886650d9e146435386a30b960c2c211886b10521ee43a880089313002c44a889912b2225c42789568f4b2b7457240e985362a9c55e8abf156618b4074882507260a423b4c7690f49047e094811f0dad23de2e181650b791e96321863c8adf002c035889b12c609fc44e88f70ade2254418814310961e9a2b7c895112e213c035896311320a1c13f889d10621e9c4b687590ea60a34207895b0df2170c2b785cb0d261fac3f3875510d600243d2882891ef01ac44d896304fe227400588f702862254418884b0f4d23de035896304fe227447b88311129261e0fe81f7041523de44b806b12c6226444a88f712b1261609f81410415260e0cd80c3031d25fe5fd8c0292f32acc2aa8ab492bf2dac0f18b6c85bf2dac3238b6c85bb0b7c16e411b8dfa046c379495984fe0a1c2904943960e17645844917833e066445548f7909e103c23181650b851e9e1bb894310151c8626987fb058a1b9605e85408b77172c4c24209913a22640d0819b11aa224410987ef0c8a1a640ea856483eb243434b414f912e173447b40fb87de0832029c8950342066c2dd84bb11210136259820c807f083425b84b280172284035804d029e245c19c833b06c6226c4b1827f11322274143800b0ea609ac0fe81f7112a0d5c01f8895113a16d407d897b07de1b941fd403f924600fc07c80c9074900fe483889106d2032c1058235007e226405880bd07721a4c34b87a70c86260c2a0403f8ff62254104889d011214f407685590d2607d431583f70dad002e0a78917113601ac4b1895911320a1c13f889d067222841b18c0f15962fa44af8bbd0ff62284035896311320a1c13f889d113e2b6c64589230f562a74627870917f22e94140827b06720d8c67e8c7918722c743318bd3120e2244545819b0e4225ac5988cbd00a60eec29e80ed0ab61a5c559864700162dac445897905360de45538ac1157a2b545698ae915ca2c04446831d114a22bc27488b5117a22fc4c38339067600fc6748c79163a0f2c4828765193a22ac59482e706e623141c2896f176632d45e4897f1949261e2078896930b17444564983899e) (ReplayFast.packedGroup 6 0x1ea43d24a69877a23ba4e9c4c90aa21502464c9d31192253a2b4cab30ad22ad2533cb1315b61daa088c70702221be24bec8c1193a1c545888b2506ca2ebc5e28bdb17e2300c60b8c2d13ea0e1c65288cd0ed61fcc38e882d106620ec1c68c93194225f2532c62309a617224beccb710c60d4423e86e509be1edc30588439966322c42146bb995a32bc3cf86ba811b2f445e9808d12f9147e28f890d0a39298e16580a981522252530c091013225224f7c9ef1139297e1e283bf080e0f5a4f7c9ef078d29761de82c494b7037c22447e58fce1fdc3f24a598b061614106435599220d5252bcbd10c762f4a52ac4d10965294e45086c90b59294645f890911b51a6e1d887ef0d3512a625483ad08a92306599860f16610196460806511ce2a9a032c0651581239e5598ab511ce2a7235dccad0d7632ba477c43711dd0b2603584f283c307841644315862a0c343c5412b887a110410641278256049c4554a4f87da0d9a526c6f312721bd2525c0dd0329292644a88310c12160c5174a47957a1ff4522ca8b0dbe224455e8abf00a62a743164a4380d6066c2a1c543031d2906146898709e50bf617e8308947f09cc29c4a3d8c3610b42444a11836a06bc2e149e390e60a5430d88ed885a17da386c6c507b111fe386847e919f134c3fd8782877f0f1410986530df908561df8214858b188c16248bf87e6124422e4893831a233c0c9488d912622345838b0915fe2bcc4768af08cfb19f43ed46a99432275412c409f97a22f4c3548898805726944488219004a0834015809e89cf284445043918722139a1bfc391117d0d961b2837e86f30de456048c180ca2b0a273c9e311810e1e4f18c96870b139c6148c4285bf0e1416f83871771287e1c28bb493cb0e145d944e789ce27921c7cc47071d287603b8a1c8c1f183c44a45818b0213ec2fd8882884b004c50f43178ff61d74212410b885a042a074c9d5062e03a246ac8d5112926460fb822313212086410889480131ffc0044887910e225a31cc0890c71262e2fe898a8a8f17f430786090a8e063a3b4c6710ed1248e282892293cf15f41f7885a873f0e7c44c42e3801a0b8a072c67701c90e4e0408392887f1b0421f46bb85da279a200c6bb11390f9e2ba83e708020d9a143c287112d216642c889889eb15ec25c84f50965034e0a280d30bde062a199c1e306651b7e43f86de947706d430d818e947306d40d885bf8b7e225a0b5c4d509a605ac0d888968cf719f433d820c946f1ab43b18a0d114221c44188a3590960ed2519c7ef131d28c63a9827503f6226a517c4b907c928ae622838e94531d8c3ae833a944f1fec0ac4a258d66102c1eb4a2381b6288601a8024943f0adc4c4499f91421ac44188577133d287603c820a94370ec444c40e5877a039250bc3bd11de22624eec3bd13b928560e68212904f0fb441347a78f4e2282406c8371019284e32987210425284619d881d1419208625b85cd104125ee0a1897a918715dc4614a0f87260832506c2ab055a082a496c895125a0f924d5c07710390e4e036805b0ae626aa10fc393117d087610e821f1155282e1bd83830b22014c54e425b84b61c2444e4a09985a27d64f28c4109cd248622d890908b920fe2a5892084b7308c12d8c24843f2f4410f8bd2843b2f4c5e8821d1135087e10f889a871b20fc1c647d98a161d843ec435786ae22521fec575081a0ff221ac43507d615d44fa4a078196033c1054a038ff609cc3ec492d925a16aa0ffc1ff113528065f4822917cd27fe44b8af10f5227f657d8b10939b22441d889cc90a701dc429497793c625da4fdccb510c50026314800882db05d40b688aa93f31fdc3ff87548497092c44b49f78d7a1b0410649f58d8210341b3495985fe25623b2cb170eca2bc457d42e9832623240c542e7995a32bc17382e8897b2c1c2ec8b08815302a425e889093cf0bac108879d13cd27ce6188cb5188a32941c789f193c6325241cc839103d27be1f982129187213c4144247913a0934461824693db186c2de49258f1a24943c349eb8bfa0fdc22b49e98afe20c441449e78006084a4e1c6550c7925be33984248e771cec39982448cdf19bc31e48bd8ca61bda054c0a9113d15e613f822912c510fe21f8926828b15e40a288968f5721342d642fb85f60c223a3cab3156a04dc09d82108c97124432544e191420d3c27040fd872e03f236ac73f0e8e22b22b2c89d0aca1b522d7c89f0f5616ba369c7ab12dd0e4e4e188bc871b0e4c4e1838c8c171eac36942d5862e0e4c4e182d505be182c65144e79386139a43fc31710fd1c7616f871c86ff0b7c1bf438585be0e12452c2df11490de618b837885370c5c14d428585aa0c5c1424065862e01921a9c2d505be0c5c1a9432385aa0c5c16f832287170c5c16f82d507151e5e18b82d50f2d149e18b82d50a4d0df616a831705be0df45f646db85aa0c5c36d455d85aa0c5c2ae8b2087070c5c16a838286f70c5c16a837a86e30c5c16a837084b30c5c16a825889830c5c16a84c115f9222e19a888a91130cd444448798f5621e21a8c7ab06a121f63d5887c8e3f1eac38f48638f56218a460c393118122fe1c988be871f270c1c743919386312c1c849e58726320a4f1c393190924c621984370419191e3a3880c83c7191c0f1889c821717f44984021820a008408549e181ae)))) (q (q (ReplayFast.packedGroup 6 0x9622c8c6fd0b21130637e89d50981222e37e888a866b1bf419a8ad715dd11f6562847c89bf2b1426f4ad995862fc256ac6fd15a92b4e37e8ad2924f2b0c5f942c38eba212c1da83570595068e16181a28f131d0c1d9845685870bcc17a82f705fa226a0d1c2c30d5e068c582889a883b165426887828347226c45082f3058608cc475889507ee17f41a3834b06ae2a7c356893905de0bd417b831103460b0c44a86af15fa22620d1c78907ca22643a187e1034610b420e41a38eb20a2445581a3034e050c03581948f470eb41d382130b2a0732161cad90f46226c44c8ad911420bcc17782f5089622541fb8afd16162c342fe850505ea0bdc21680e50216249c30e806b0f6a0834161823b078200ac1e44b0d85de0bcc44a83f70bfa08943c482f505ee26ec3fd83f70bfa1d0c216810b11b6252c3e58ae112912c2e56c8899112a2bf4585814311412c2e4508a9f112a0fdc2fe82f30e860cec1ab817707322be41d68b028f4722541fb87a311352c1644a83f70f47225c44a85710bfa0bcc17782f505ee112c4dd85050c3221543d186ab1426233c3e58761126324c42fb48eb91420d0c475833a960710b4325846095fb039454b4af982ee0f1a57bc39912192bd630e8aed877a28fa571c28d00ea09aa570c4c9030a2a3a56fc181151d2b6656c875f1386190c44c494d8b9a253256ec0a5103d2b66038808115322262531c855119d1e262d885b306ae298a09ac7890b5605f409a8a8e95a30b2c05483e4959f21dc21d85f68f1305940c287888083227c450834706860104169437d8dfa2b0c4ea8bbd06f926fe562887d137d2b363ae87c095970edc4b04ac98c3615c446c4ac7875e084a562ccfb10ae33f2561cbe715862f9c35a8be8958722741148be891131bf456a88888ecb2c043b24aaf87e224344ed4a03914221cc3ae880893b7116c485845e8ba7174c0b988968533226414c80f7126a1a5a20ec5a31006115c075841c921b0f9420e85b091fb02940594815913a1ab439a86d68fc322743228aa28dfb2b240a28aca8d43225c5798aff13b50b46450834f044a0cea0e5c8a1044a1382099cbd10d422f4a069c1d301aa034c450410f914223f419c410191321d0c3f040d581aa22743588a9281ab040406a87fb039a04cc087889915322a4c40a86c51405043e0e980d3114103560e980d501a6228206ac0d50ea62264072890c81ab074c55782d103961bf413a80d311321d2408780d48dfb1b2454941cb955e194c16881cb15861b2437e875309e52b0e55781d315520404168826b0ea609b444c8749121a016c1d38a990d2d24360e586530dfa108409987fb03990b460fd889a821f228444a8583021d03560e98aa91132035406988a100ee01e434b8699121a0e9c448889514b200043288a1d124a1e7444f82a905a104060e5810095830dcc4f24abb93e23292557c1d3155e034c45044eb8fde13aa55cc877156f14143e040d58c261a3c1d888910602227a066c0d501990406329810095631fcc38e4aaf8d7e2a4a168c0a505a10d5638f89f506a92ab641d838c955307240eb892495432c1c0b78b0893fb05cc56d8b0915ca27f254ac1b100ea25aa0e5c1cb03b62492549c653124a28060ed856a92bb2a643ef474f8e9e257249dc6f712761bd240dc23304d51a6e4ea8a1913ae0dea087c7d31532043c1da437193aa0dc2337cae715f6299a0e9c1c103a62492069c8991526051404880990a56194c44a8aa1156224940ed81d70ff6227c64581cd0266034c44c81010cde2a5410640d39552034c40d858514b22a6431e40d399d222645568aa9044a0d3c4678af3197a309464e8cfd15920cec607810105560ab454c820d0c7a1abc5fd869b113201bc069469b94321aa444d8a1d10fe019456a888913aa280461c8ba51132258c2bc8a0513ae1d24142869b148e22445458ad314162bac573888d15fe2bec3b2831d14ce2ca44528b2506e62aba558c8990ca624940ed8aa311292abe1b289e512ed2ab658e8a9b0bde1f02069c7fb0362034c3e087df0be61fbc4b5889095570acc22d4aa981ca2262550c8950ca624940ed8a9315422a8c44c4aa593ca2f22551c89d0e860fdc3304aa1924a227c0ed8225153e206c2b54a9f869e0a9427088eb068519be35e866e8203043c08086f6953717cc58e4a998ce219dc10648fd91fa0cfa54bc57b0afa08321b8c9d706e12a5644c83a70cea1ce434b4a93912e134c3fd81cc8fc30e9c34b42b78fc224dc3ef40b5856e02d2340c6810d06115a548c50b09652a3e3c489330f152a361dd82c3074a083420589a2950f036407083c8950b0a2413d826e9203225c311890095070d945888b2495030f6c1094a7f866e063253dca7b0b591e3e269878e94fb0f24197824d814a0b2a011c24500460932151c89d07ee29f205bc0b705450d9646083648e3b230438e437391820dca451c8c111450c76460831c86472304191437d91820df253ec89d106218d253dc92f076901ee397807b04d929e61c385af19163242524c89507ee292253bc1af03150d361a6836c85b702e416d4a75806a2632539c8990c260c044c783b1112129c645088310d62202a4bbcbaf179629bc4538bf31162301c45a8c1b043e30c44628a2b12ee1b4a537cbcb139129b645088750d7e16b2535c42d0bfa17da3d2cb150eca) (q (ReplayFast.packedGroup 6 0x20e60d381948243048410947b787da102c42d42d586a21edc16a481f8b2226e44e547af977a2ec45e289c08ed31d443d746e5928e084a2aac5550ab6084a327c3bd0419189e32586390776246424643558cf61d34398432f960e2c42191c64b08b5068e05d80f30a7900e60d1832300720d54358832e88730f1436e435590622252197c14510961e9a0d1c1a311350b0e32785ab02fe260a0d1c1a3065e0bdc0c6889507ee00e4418860f058602a41f2858306aa19e41c5889886ab0cbc17b81a3031a183c44a83f7007220c416180a90b560f9417982f505de26ec3ae83690ff60d544258ae101a6192a1aac9db11310b0e01c8323112a20c435882c308560d5442587a6858700e4191889510621ac4161884b0f4d0d5652c838b11310b0e01c82f705e60bd417789bb0eba112c0d1832f031a22541fb88310c1e25ac0da836906461fec161884b0faa05c4069864b13b62262197c0390d6200e444a883106460cbc0a2884b0f4d0cbe44d8039064622544188355014a0bdc17a82f305de26ec01c889506460cba1aaca1d00021d74218884b09021e9c1da827314b21f4c50b432f8eba20c421882f305de0bdc3fd82c310961f4c3ea87a7065e285c52c432f8002195441c8a1c820b248422e83b302090c8e01c8323028622541aa43238072068c17982ef05ee0c8c1978225087201e453e4439831a2254307883107ee29f410c88990e8616145684323834610e444a83f7007220c417b818d0c1e0da4191875d05e60bbc358884b11321d0c1c580e51526120420d841d007e0eb41f289ef0152189a2c2c5830b0a1ae224ec23b099e1b9450e443980720c8c3ae884b112a120444c838b11360bcc17a87fb01ca083411d84cf143a07a43c1441d94b203921c5c6b10caa1da21aac8970aee24021a9c35b09390c8e186889a862b065c0d3819285fb0d8c1ce42cf8f2a1e6c45640ef883a0832025c439074e115a01cc8a10072050c0a289008073226445081a305e60bdc1688ac5009608cc167836912d60634307803910aa22541fb81b50e860bcc20d840f09be0eb41d3859509a6233c2df865502c608341ce857315f100e60d18b1d11420b3c56d888b05ee0da4502837110fe019456a8ae9111a0c7444a83f7031a0674307896b0052015c0da804b0e12303c1198ac5193a0bcc1688bf911321d0c67482ef05ea1fec44b8af3089206c453c8a9d1432087455389d70836265452383ad15162b4c4e586a10cde2ca4592837306ca0b7c50f88a909d222d401c841b075a19cc217874d11a61cc44a487d50f96132456f8540807330e4502837110fe2a9c5238ad31432265454589cb0cde2c941b2805700520874645870917f2226c5de82fd179222ac5ef8289124e301c60d8c3106fe09bc5158323174a0e744148baf02aa03bc5e28b0715662f6c01c838b15b2301460b42cf9142012c607822f04662b1417982d111321d0c67481a3163a0bbc17b87fb086201ac03a8267143a281450c8c39014a207c4eb84d5112a0fdc481899d10522a2c1e382cf13961e7c56d8a8f062a0ff42ca80e4862b0fdc3a18c8b0732267425e83c712062a2c354887f00ca2b544448a051432275c1428709193a2fe444b8af3110a2a745238ad315d62234350831d16520dcc16f89790cde0d4c5928365143e2ec45e58a6f114e249c4588c07116a306c10f8c3114562ef4191404b958a22640d1835511360bdc0c6896b00520da445082f30676225419c804b06960d1c1ab82d105de0bd422582fd11560a24135885707ee1d0c217899d062921ee0cb81a903251b963c1865703b1137e2ba899686ab068c58e80750d522264179833b112a01ac2188903148a2b4c50c8a0513ae2a2c4e58ae715b621fc0328ad515d21d9459483730e2a01e403b835706722b141688ce905de0bd444d8bbd0896039454e888b0d5221fc0328ad515d2223418e82df08621d0c4ce89d712062a2c50c8a0507ee32745fc82f305ea1fec607870910ae0c5461c83550c6a0e641e38643097a322c4bc8b110a4e2c943f983650e3a287c5d88bc914de229c49388b1180e22d460d821f186228ac1918af30c460ff42ca827302e10d56359839b0b2a08ec267878303d2082a191c709143228145fc86d707320f1c38384bd191625e429589f106460d4c4628ca5176232d45e2887d17ba11f456c86e51806137c60b887b185a0d5218ac7430ff619cc35688150e9a03ec38287010e6213243ea886710da1f2c18a81710f26185c4564ac5861a226a1a1c8a1068e0d641a14a2d8e3e21f443d82d588fa137c372403b881e21545264039807600e45168c2306fa30b441d89f5071a0e1c6498ca70ade233443e847d0dca137c43d871f10860c341728bbb05aa32c2421cc9d1942210a561c87b09bd29e6450834706b6208a4eac347069622aa414c35705951bf632a88ce834722540d1883110e615fc358875d109620a2191c6fd13aa281450c89d7064525de5618ac512ed282e5628a7892fb2b14561897c93971bf44ea8a0a8b5f2b142d748c18dfa27544e546d3958a1b4a16acac30dfa275446082d490672b0c41948b3958622ca274cac309d10a164ea828486a71bf44ea83528717275437e88c107151e5e4ea86fd0f2d149e4ea86fd0a4d1b6e4ea86da8abb275437e855c8707275437e838286f727541bd425993aa) (ReplayFast.packedGroup 6 0x266a51fc64b084d193e31183fd04e628fc56f864e961b1d34287848b0e06192a577c89715de134c311850716170ef429c40418eba212c0208a94960b18442454afd94b229c2301c8710ce61d343014611892a192c24b84c90c222a3a305ccb105ab218c30582d486ab1cd4217835495df225c4808ad108992bb64a685c095bf215420786230ae629940b885cf04712b5e0a18a9495a3215432a875f119d2b16205848a9583225c42a840f0c46293e26985be9493291456949fd97ba2b62403ca07100d0cc65278b1082ef22541cc858502ee0cc2323c8650fd6183432348d78c9619e422e42d39316106a002c591000a27f43a342cd913e0b4c46b82cc86db2bb42ca41a586ae0d3c31a4107860e0d2c14081a506d900be0fe8a49130d009e448819b019e009c083802f031d2af60cd806b141616d428486a28b730d5c1a78af68b6f25342dc85b7039919a62ca87bc80d301a40a782128ccf225441886670f1605f40c28668953f08fc0464a7d9336276a527c7a915e51b466568caf0a560bb417586d09493283423a4a47940e0632518ccad195e1e743ca879f0c9622b4306845a945b281454588911432275c4e540c1818211d2458c8a10286043a0b9caf31622299c45884bc82df2c1c58484bd02e605bc3b74a1b832e065250aca0d05a122c633285908f271e4c4cd41139162115a017c113005d282e0358368935307f44d449f385c209cc3de49e996520dca4f3cabd15a526fe06580b692eb12ac55a492197b62b62484cb11121115d66018c16881315d42044909978a2c941b28bae91fb1f7c49587e291ab12dc65747ed945630b43f648bf843e20a651584ec807b2f7c45a8927043e301c4628c1b0079206e2c88ae68fdb27d450547e996522b023dcc5910ed51ec65e88bd3013e1a94456466b84e619aa29dcbdb15b2300a10dcbd104362f4a190c7af15b10c7e1dd853a838b1a8c2c3402f80ae1fec01741c395662ad43a3823d0aa900f64f986d2805f00f4017831f03860714190458d93e233a42c646fd964a0d92328c59115ce2bea2e9ca051432275c3cb458d994a32d443189be8b0f05c450a44ed918a27c44ba86d2896f0bac1768210894f0d4c48b4477896e13145484475828e23f2238c4bb0bf612b428e83a902fe2a5c2d9442386ae20a419d80a50791107e39986730e610ffe41b883511590f5631988ac87570834193c40b13cd0c5e1dd847108ea1fa217bc949122a1482143c89710aa134c4808287077a161c37e42f58eba21cc42589e885e720b441942ef8c86270a11cc8551426233a08ac5730aea083202fc085078a101428740558ea62002022c707080101060a28a71112900e64508225153d00c658385d3161100a602f842d00520c3444d402984722284014814502862402014c2ef05e608e4450803904660bdc17a805f08621ab4136881b00aa0104018818b031a00a402288ab0612226a01cc239114200e40a28143120100e602f843105ee062c08a8039112208e4450841f112a0fdc1798327113e13c41d5839d06c60c5a1d5c05f08620bdc0c582f304720b440da889507ee00e444887fb07561d0c44c43ab878e0e6404287c4862f10ac21481b50ff6165418b84f115261f1438387b90ad611d432a84ed0cf10c5e189889a847308e4186889a847300e44488a4900be10ac33c84290eba1fec44d831309e208e432a831686632354109431788e611dc1ea42398d62212c54987c50f721c1c23a856d09da083202fc05f0e8622620fccc9d1926210c65087ec82430eac249876681ab2a6418b407d8ca2108a02fc0391122017c304889480bf017c0a287b10d6200e444882f305de22540fc883105960cc442587a680bf00e4448805f0c12225202fc07d0f621ac401c889105e60bbc17b87fb112a0fdc418805f0626226a02fc4f100be0c3444d405f949e1d7442584a704720b2c50d80a903f2118402f85ab01aa04821dac58d099a12ca03ec7b10d6200e444882f505ee1fec1ff892100fa22541fb8831076a0c3444d43b5949e1d7442584a7076a21c44db8a1b08ad01f601c8891124213c43d886b105ee1fec30786011212064c0c68893036a01f4186889a80fb1d744258a930f8a22fc4a3807d0e9a28c2490c31311350ffe3d886b10072224417982ef05ee1fec49084f1112a0fdc304883107fe0c3444d43ff949e129c44f834f059602a41ff88988f8b0ca410983bb0f892486189889a8f6300e444887b10c1222523f6ccb714591ec63f687b1028a24023f6c7b10286228237ec20d0b2a1bf23d8c7b10e8622623f4c3c507ad1ec601c8a47112a0fdc45082f305de0bdc3fd87b10626226a3d8c7b10466089419384a7105202a444884f107fe22623d8c039148e22541fb82f30ff60cec1ab889f05a2293c53e461f8ca615aa253c89109e21b5c1e387010e0a0eac490845708c21fa43f684a7034622b40da861f05d10c9e44884f1112a0bcc17787fb064e293c3d88357132e0b4a53ec89109e229f449087ef113129f644884f107ee0f1c53e83ff113129f625c839b01ca2262527c89109e2225419384bb0f622b842d54a47861a226a50bc64b0ecd216e2c4885a93832104456499789921e7c5474983836a0ba2490c8910a960eac28c481f953a207a458c0eb08b522162bb8894807300e444f485b881a293a40fc6db103d))) (q (ReplayFast.packedGroup 6 0x54c59083a70836183c0c981450442297a074c743133a225c1fb84df081e21542df80e909a2132c3a8874b15322c8417783a70836264c46b860d01dd0db61fb889710aa103c26f8479085616fc2688b2083e722541fb889710aa1d0c1fe8457075a0e9c5908081104201f452f4153912e13442b985c081df194c2e3878c81d3225c20788550b7e1224265864b078a194c37f407d912e21541d683a7164203bc26885730ca61bc45764057986220a2020c8910ff6015c577807d15ae010203ec057113207cc44a807d00d6015c44c87fb11222bbc3ae819b0a8614243de88710196033c1e4836d04fe1d14425814312d606d40b88b1d15160a6c032888915aa2a7450c80e915a62bac446831d174a229440c880f0d5218b44358865113e14846458abd15b61a843f48ae500d6050c4b581b5174a066c2a180cb019e0f2461c8509181e2c743848cbd0e8a09fc2908bf90cca2af41dd86630b222bcc1ef83a517a619bc2ac88a9164a18ac2748365080222d45d782b307de087c5378bbd1532249c0058c07141a306c4d58c3102a628ac583897c83e722540f943ed84fe0e5c4b1436d92c6226a18bc74d083d01f602b807d113207cc44a423982e208e2103c405084d07ce1c5875d1096039457e407d80ae22443fd8899112a1d0c1c5875d109620c41fb864708462a4c24080e5028627cc51b8b2114b20c5c43584cf096600fc4ce861104260f1422d84050b3a109a02bc895040e228403e88991122015c56b8ac080af224444f88a1020e01ac645876319d2303c58e8c9d0e122a2c14d806515aa22243fd8cbd0d522b0452281431486241456982d113b2248c4b580cf15d62fe40da80570792223451488b111360c741ab836302c6055456d8af30d422c1c5728afb16522c441b98b2505be0d9450f83ed0ebe1d8439986730e9a26bc3a7841f10ce0db426481f286db14e42a083bb077a14842ca89d30aa60db21f6cc3912c62e9413d8a3886db1d545124207912a224410388a115ae2b02165c855129a0f1445e4271913e0d3c1ca8a28840f28141b88a4515a601f444f8763113233a458e8a8b0ff628b407285950816209c0a282d117f2225410380e50b2a102c3b0875f0cf21d0c339874d0a1e2c34398848b0e0a13243e4886d10ce266c2a985ea840f30e414d806511122b54575888d063a2b9c3b28b2906e60b7c3a187610ebe19e4072859507da252c6458c0f153a1c2465e836d15e619bc5928365143e23345128703078a12f44bc85d30fe61c745d88a6f1796249c45387af1166301c56c88b51836300c10f87ec80fb226445088910ff601f41038ad7112e226c4d4828d05960b341388894859b052c4b683c90eb10b2e44a8ad7112e226c4d48855119e09c4165889e84e3134c42a806112d6248c3d94207912a228444887fb1582050c18b889111422b04035814313b2290c067896b11422b040a1806b124606d41e48207113e043c1b1816102e218e403587530eb209c444d8987010626aa103c7bd114219cc3a6872f05de227c087836302e207ce07d8acb151901f644c88a111221fec03e8b23112901f644888a1163a2a2c14d806511122b545028371148a2b4c575888d063a28b4573876516520dcc16f842302860c5c44a83f71142108c0a1807d18721d0c6078b1d197a267444f8c8b0c9e2bcc3378b2506ca287c0f98743133a322c44f83f701ca22846748c0f193a1c2465e807700f228341688bf9119a081c450807900ee283411d83c91136043c4c383630939081e5908a250e0e14ac5d2897683e725ac0da81f307ee22840a18c3919d21c243a988cd11362fe411282d109e6043c13882ad02c209044d5898683e72c5c4a382cd040e07cc2d58ae0859b28c442880fb02e2265c2848a370a86226c11a840b0c1e114420d85ab07820d5c16682ad141a261c4c64a319142108c0a1896b036a251c0728a31146e2c84040823b099e226c2c38b1910ae2c7a591cad7158118e631c80fa862f0394218842912d628dc59081b5099e0f7c18b8a8e95c3084c1e286450db916ae57084c9151e05f42d54b2195320bbc1064b178f8207ac51b8a3110a22c163148768946f140454c82ef04e528c62058a2509161c0c30841eb8e861fac0f548cd993a1d443a58bbd1792229c4e484e9124e22d4603821f183630c451589f1194a23343698cb5195a32bc295879b11a61814518464f89a62b4432744239582225203ec89511422c5c56b842f0e9a107c433886d0ce6226c02f80e502860bbc3a183f7133a227c03e842f0e9a228403b807904ce09a451b833906c62a4c24e8611158a083203ec96b036a2c64211842f0e9a1404139807d0816026c5824423856e184c3f38423055a0f24087836302e203ea211c8a105a2108c4a4840113a61d5258fc3c911612c6e50688ea9633039406781fd0a86183c3c489db004a18441e08703144a19aa58bc89515810b2e4b6814d02960f2416b8a3703d10296450834f11d602941654b0f8e0e1b621b6c75f09a6188c26f836c95bf164438a47ed982e30c43f64a3985ce25da18bc54103020c5a02fc09700bd1ece3c181b514721c840b884070de20efa243c1b1028625aa1aacadb0ab907ae306880c814b02941ca407d8e9a10bc02f8b0d0c72102c07d821306aa19ec428884100fa219c139820d056e0ef43d9848703d6) (q (ReplayFast.packedGroup 6 0x2ac2262c643034912c648a86d882e71c1c37d400595e6225c0b9800514cd127604b808513dd11f6219885a88f325d455944779566155455a4475845e262205ac14b002202d222bc05d00b22bd218ec7610af611da16fc31d05bd10e645188a4884b0c74452438988fa0e221c0c47d0701108e49388b2883f249c604441d924e301a1bcc37915a901960328ad486e72cac1b9440d957e2b4a0d0c06103410ff650a88a087732bf4450438b925e16121b6c67b136500fe52c803e86ab0514441433181362982195c50314d1003e0078424861f0a740638301061d030615680c0858b0fac26f42a18c521d3a14cc0eb05310a1e150899082fb02a419540a580da016c2ca400b814a002c220817c84970d5438e417d801602942fa87fb001622640be800b087a02920bec59506621ef20b2c5951641029644a8891001622640be875d1142059412587c710de24ac43480a5064e165442e88970ae22154565840f0c360fec25885c300d21db43bb83c50c8a19b434f869d0b75092e125817d0eba224445080a510ba0592125c895113605f4005889902ca1fec44b857110aa1d74450875f0ec20c5c193840f0c360a542ca8a990b8601ac2fb87690fba2b2c2e585d1129a167c2d083650fce1adc1cc40a5814a22520acc8970b12103430c824a814b002c282817d11321fec05287c702b20c9c00541598b2a0e2c0ac41a18336201a0acc5950ebe2bd43b9877709920682052c00b0a0a05f43ae889f0ebe1d843b1889911221fec1628595153208643ee8613050e0294282861d02b10a1e28287fb050d0b16193800a82fb1fec005889902fa0db2149c4d107f50a1e44b828705890566565815915ea0ef448a84c905260f14346868b0db10e2e1dc896082b30ef4565829302b21a34290423990aa08e21b6c8a110e60e2c1b6865882fb002c0be85f302fa1fec00588990bde1ef20bec00b1132059444d841d10ee24ac3db843902fa002c2fe889482fb01ac1b287fb02fa107c21183fc883f1fec0be88fd0846107a21cca99164229a21fec74314c20ff4581442387ee225220fc74314c22c0c1d686830c5d10763fd87bd0f6e0cc21fec3ad0d1618ba1b2c22504fe258a198c50b0a1a2c820b2c89900161fec1988433086e1654590850b0bea1ef208ec16502390cc6005889906621d7c1b283fd11290d96198875f0ec2002c44c8743112a27ac1d387b704190b3e1678cae8663002c19885f306c90ff63a189eb074e2a5a1b2c8990ff6002c1b288fd0fce0cc44378869083a05f41fe8894883b2264005836505de22543a189eb074e1edc10643fd8e860fdc4f58803075a1a2c1e286dd106a266a1fdc897081e27b21b2c00b113219c433b8365152e22521b2c00b11320cc43db8365112905f62628a8f02fa2a421b2c6770ce2083443788690e8617f41fb89eb100611dc34083ad0cfe0f141b288351336192c32987910cd90d963a184570d020eb421c43319132002c3fd8365066222521b2c36511290db62c982950f790d963a189eb074e0d94193859486cb1f641938b20866319dc19883270b290cc633887bd064e0a52134c1351969083e2ae871c826b235465640ef8f2a32ba074c89710aa1864527407d84620f2450680c080830cc4337402f981e305a013c0910c4d002e4488041018600bc52188970016267c44a400b912e2154448802f033601040618513081e01f40358a0b147605142de84d1004e1d7c44f89af0015009e4488041005e144c0618899033601f4505806b112e103c51d8855028a16f426880e9113e002e0a6814b028a01ac0138a0d05ae0f2400581ff04d60764107889a81d319cc17789ae80fb227c44c8897112200bc0208513081e030c44a8a0b028a0fec42a819b00d628ec2df84d1153205340a58027141a0b5c1e4889b03ee002c0f4874d149900be44c80ef008201f40d788910186050c0178431031500be58e8a8b0536019456a8a0506e229145698aeb1122010444c807d01d21a84594837315e61fec56b8b1d15160a6c032888915aa28141b88a4515a62bac446831d05be050c0d787431122030c64e8709197a28b43378193164a112444a860f06ca01dc03c83f7133a234c20d8a1f13b614ac44f83a7141a11d450e83c906da00bc3ae859504e2322c67488b108162fe46078363174a25dc61c874d04d21bcc0f4889a805f000444a83f7005e212c20e8666805f050c061833b06ae04d444d802f03d10db61fb8743078a192c4a4864505a220c436e40ef9142212c3ae838b11422254538841c81d3050c0d780c301d210c40c540e9828606bc06187fb10aa1d0c0c988950c1e0fdc1fe88d3083603bc1d38b2109a215cc41087a280fb225c1b68899008203a403e436d933e2252169c697126a1a3a0f9c89710aa132c54781850b8103be1fe8457074e1652074c8910ec622541fb875f0ec2225c42a87430186103c33c84df133a165410c83a71136106c30780e9112e103c42a81b50b7e132c3bb83c50ded03a60c9814502960b5c4b6822107920f140f486f680fb2264448804101861fec44a807d036e01d40c5898b028a0db40f9407d87ee225c42a8743081e137c03e843108562c842688573110e16fc11081b50f460b4a03ec89707ee137c20788550e86267407481b50b6e03bc44b83f709be1d0c237845d074e01f40408b2081df) (ReplayFast.packedGroup 6 0x3e05088a1112a003c358837682cb1d0c1d8845482630ec428c40a1814222542be857b09f6226454c80e10882237c1de40e187360592050c291113e0a94007831309f6251406e82f901420c4c44f82a501ba0be427d800f01c222542fd8ac911b216040358897036a2a1431b8199026208cc17a8a79055e2562098c06b150a0a943ac828b0755028644c87430c020ec42b38613054a12fc403842d0142119c237861b06aa29cc32288970f9a1f0c54c868f026226d439684b4855f0a2c1af87d681c3227c18982a501ba0be444c861309f6110421e88950bf60384119822f0fd202040b240e1888e2a14220889f06260a9406e82f90c261f643ac875305160eac149839b01c107e655681f885231ab433d889885071114564421589d222d20f9c9a10831075e033826c837325a444c41a9907e1512007c00f10e622820bfc8310a41003e43b800e82431c143f1411d88e22252007c873001d03863798896801f003c152889e816b0f1430f8212814310b430084ad1041003e0fd88990fde13ec44f8945024222542fd81fb113e251444c87ef001e13ec3e988690f961efc43780b501c208bc543811d0fd208641d483c90a2e051c05040e1801e227c3e988690f961efc43780b511d60d1c0fd875905160a240fd80dd05f601ac0a181af01c10486300842d0e860ec40908a51095a084c3e9898e814302a4050411d8c86270a070c9170329036644a84bb0a3a05fc2d940b5912a17ec0fd8945062622643f784fb112e186c2078571035208941178a87016a1d4c06c8753045e089444b8571081e186c44c84470882200408e40d980d6200408e889904320ea446f8215059a216425682fd0c7502d644b8571081e186c06c8231045e17ec44c80e10fd208641d4820b016a145a06cc0d90b961e420d4c895112e15c40fd88990fde1f643ac87530de504763f486430c7a03c437788f7096102d605480b481c3226432186550c79036644b840f113207cc42a83d701f61d543538906801f225407087cb046607ec44f894511321fbc3ec86b30d5e22542fd84fb0d22003c0fd88990fde08cc3ac828b05121d4c3ec86b30d5e22542fd889f09f61a4430d8571081e215452681e90ca61ecc095839b037206a410c806905ae0d4a007c8970c9e003c06c86af112a17ec22385f10256258c27a84b90506047428e85b3011e23ec1f281ad04261b2c0eb40d98fa61efc14886ed0dd610143c1878d02ce036454b83a907421a1442c40d991321d643a980d90e8a01ac1364291912a08cc32781fb09f61abc3ac875311321fbc3ec82910bce2a5c24183bc852322640fd87590ea61f643e987bf01b21d14035826c81c310b4481889881b321bc4348899112a17ec06c86b30d5e22542fd805b09720c744d3851d0b6623ec1f281ad04261b2c07040d987360ea40e7839f074212b410986cb052217b446e400f83f6003c15785ef00ce082c06c84a68f67134427a41a98c3607ec18987b301ba1fcc035802b05f6256416b8917035120863008a1686ef22842bf883106ed201e30088ec8fe7037417c47e38e020f141d787e28d231a4445087f30afe22523f9c7f30d22228435886588fe71a4443988a08d2307ec34882a5113d1a4634888990d5a19ea348c89f09f6251444a85fb03c622643f789cd0e860ec425d84b90a321a3c07c88990e860ec42fd839f0d220e6c2b3806b06ca12c23f6c57b145d12c629083c509611fa6119832703ea08ec1e48067094f00d401543ab80d603740d7814305f6129c52541f587360eaa0ebc7bf0fa621a443780e18ca622640fa899903ae1a744e0878c81b3038406c41f583ea22622afc55f0ea91f8e2b185188fb307ec4b946f3881e2154379861b11ee0a4c0dc8a5e8f930a2c13741b991320ebc4ad89a110b206e409547b7874208323d9c3c1006e120a10bc657042d1ebe1b082da8f470f3c4e140ef81de32b206cc0d904151a4644c83b10fde2a64348437786ee25041ba479596220dca334c2950cd10a4e44b8855052516de1d6849308b110de21b85b68f23234444b476d881e170a3a7c3ad08b11c76450858b109a280a381c93915451bfe55887a91129002e014800a8def1ec4003821c8b7b183c0cd83f700950e2644b84d30d4604662de85c502320e22378c08d047a295a17ec6ab05fa011236ec40f0df115962b289ee8d530f142ac87548d2f1864282868088eb07dc23a45658c8a1592346c7e30942141c170460b93e232446528ca10ade182a1c4c78b039a255410942a38e860a8a1b5c38906d51a062fe8ace8cf721dc22283168ccf051c05b464f86ae20c44754639912e18642b884e2835306a4525404587ea0112013c089004d0e3e616838e8bf317e422d462f8c3a2c2a313ca1f17911846617838e89ff2a7c52b40438292010a271c897098e1734271404d89fe0132306c3f3161d0abe0a382ae8bdf0524157438189a60732197c38111010016002832e89c7138c48d89568ba727fc37e45c18aa2154c45645b78e860e9c4f541d9930e07622d5c8ff0675167e12c862c8b272f7c20e4591981e20ea2c4c22f04622874523458580a220722b9c0c313a1064e0da81928abb15641ed44df974a140a099ca9d1516224449085030266086c26f45558da232d2286cc1d186104e655981391569140e38889fd177a20b226fc1c30a4e))))) (q (q (q (ReplayFast.packedGroup 6 0xde61bc8ab300ca0a6c5458a8911ca2ad2090c121112107860f0889e8b17016c2f7411d823a22422b2c89d0e861592258c4b111390e0e2c589e280830e0c02044bf811212fa06cc0d9112106e60dc88908b7b1ccc2de407180e21e8a18bc6ad062d042e2bf810a87bb02041ee45e780b21e922d4c2a50ec61fec27545978c1a2272022c04511390a8e151889c8a6b15c434b449d81321272177c6af05dd0bd635882f489cb2284272833886eb2284404893d06e9135e1168744818b07f40624475905e191a15ac2b508e911f6359847c864f1acc19344538e92114a0e4c1c9184511a651a88a088bf017404088a11096165a00cc019002a129a00dc01f0036129a187c4950bf1041622d860f0209090e3f784f1094108fe3398898840b127c2f5420390aa19020fcc23f1009031e063889482eb07a42b041238e161d2c12140c79132031c44887ef0d8a1b1c13987670762083454c89dc818f1b145d2889902462bcc44b86bf18721ac45fd889d127a1b2465e80c7153a226c5de81fb0406286412c887f00ca2a9c19a86dd15d61a844468439112a2b6c06889b709ee281407289d70842296440f866f06e627945e488a709d2042c58e86fd175e27245e2841d03f2227c17e830f193a158426d826d09ae150c26e86e119ce09f414581971916303c61282e7183622dc618821f145623144f88ca5196a21f41978ac30e3e32c46508175192107e644c86c90d62227444d893d01ca10840fc830f113d07e63588bfb177a2e9409182031432096443f8065018e2a7455386dd15d61a845798cbd0d921afc44e889b03f61b1449e88990d8e09cc44a8adb136e28144eb881f0cde0dcc4f28bc901ca29640858b1d0dfa272420e8baf178a0cd44468439114e13a43b5803f05c2108427b80d1112e30e4136846909ae09f43a9828b0012303c2a18197183622ec0fc86c5112a080c44c8cbd113624f43638273018e039452c803f05c2108444f82fd0ac21fec26783c3151a1bac37086530b0e16a42d28a3e83f3191c0fc8cbd113e050c152835308bd07e667388090f6a1f4c3df8205100a30c45158391113e0bf41738c9d0ac2231426784dd0dd61b843298587191612f432583f113e22ac40998427194a20b460185d50bb6305c3d88c2d106607e20bac9f5185a305c6018921026605d410e44a5875a0c141ed430f847632f417e87b30cae15820fcc9f503f1081644c83ad0cc61a4a085c8730215080e35f8cbd11361b243d540c7913632f406382fd113d031e44c8cbd0d921afc3d580e5084208141018123112e1ac444e86c7127a1b142b086570dd21bac329845107820eec44a823b01ca32f40fd81af018e00fc3258213113e122c1f889450f6610b4153898b08d20c1c4c6841a840b048c44b81af197a080c06386c50d8e226449e86c90a4a14b429a8533113607ec30e80e508420b8444a823b007e227c18789450ac2073415386570c960c1c50e80350a8e263423484a508360fc431d8a808407048c44b86bf0d6222743648cbd035e26dc035819b1496080c1028984896f0a944a244af85522512225c8910fde0ec425743e9852a083454c812b11bd0f76448836f0fde1d1a0f0c4b703c208420e4cc2504b625c20c7c3bd0882196a091c89907ba1ac444e86c70d921b14091889f0cae32f43d9823b041a0392091c6c70d8a09cc0c781c907d222141ee86eb127a227c3e18895197a194c44d81fb0246188c3fd8a650d462532091c30101a206bc53b844b062604fc0a0815b054e082c07ac12301ea179a3e1c89515810fa636286c7031e183c44289e2831f1b1c362818f052a21cc442861b14d622520c7ccbd0392034444283dd0dd61b1c362818f0a8606d41f484cd01ca08320e4c6c511221b1c1b787ef03921d9c44a41c98d8a1b1c10680e4838307040e486948f67214c03b8079143a0aa442f476791221d1e25c89cc87bb1d9c21086c705c21b1422684cd197a1d1c068889107ba22523a3c7670842225436382e10d8a11343a38cbd113e0a7426683dd11220c0447882f903f6226a17ec29d03f60bf23d5c1fb15c5012644e827f009209123d2c677052a23ba3c6c1b1130a062a3b3c89901c91d1e3ae8a628cf71ab433d430b86161f723a2c0490085048e10589e1006a048a379c8970b7615c43c846ef996a32944f88a2b0ddb00bc619445f81a20c544558303061111663b3845f08b20acc3a482448dbb279c3fe8a488d3b21c419d45618ec21fec2b046918e1e1c5c456436386c6213c19c468f80d60d92342c739133918f63fd875d12dd010602086fc8c3f195c42f46038e9a0f62126c24d113d17c644b861b0b7d0c363fd830d0f06133a2f7c4cf0099028605088a0861724fc3ed429185221a741854109833604222f3c9e1144116ce57286a116021e9228ec3f70e6a116a28cc1ff0ce613ca260c745113101061b8887f154e279c57384c10082225225fc091075a2c0a107caf3041d0b3e1678cac896b1d3436e44a78e8e22443fe44838bfa2252238c8a10b161eaa227c1cf042510f645088710d7e196220cc1450afe0da2201c44f02350eae39c86bf0c050dde450884b14d90d560a28a771092225a183ca1d130a29da16cc30705b10d1e1128a52867b213420185c885fb0c044de42cd8ea60a344a3400f83f6003a148c5bb0d3e0c2a050c3610679) (q (ReplayFast.packedGroup 6 0x107e5f0841e88472f842114829943e2f2a310c9e50c410dce58983728dfb2c4c37e437986f22ba2413c37915d50cd61bc833480cb0194574482180ca2baa38ac0650669183630687148ed718343b546df8c1a2b9a1b8c3710dbd207e1b8887e84b3096436f47d780b6020403687fb0cd50b2e2e682ca83f307e445040b7940e02da2fcc12b0bf1162e040858a8313062444c45dd851a1772385c2ad0e151ece42587b288e31afc3eb407188e2228202ec05d00e1202653d88a0830f21bc0c3475f8ce21d7a2f3c05d0bcd0f7603683dc8fc7228403e81f88e631d344fb873088971d0c448844b07621f8a348c39d0a41161e44685868c93066c34842df93d20b7a2c3c64905bd15a612c887e88c3225c57887a908c105ee01880190ad205ea293c40f10aa2992141c877050511c6439875d08e1147e0fd81271131083e293820e87bf147c44840bd87be133c2a080bd0b0d1bfe186820c819b0c0406682f88c8f2514323420f8dfe083a169c2d31131201e26a8adc8e77227c0fe8987141a0932027c8990d2a1a4c0f1873a808f011c0278227028226aa3f4c39b0ad501c6040842100e11f260fd87c88913122444b429991320eb414c84548fc717f41fb8b028f5727f45de882c8a2b0ebc28a4463912e188c26684628f1f05c448f82128f13296454b811511422b5c44b40b7930a02dc105445d922211723c3c9a3077615123c2c60f0bf60642272c8571096139231ec8710c791dbe11986b106751db644c874306d91d6e3108ba513c91c1e3a5875a812b22743838028805b025401680928ed3213c3b6470783c618d2348c0d10a8519d623f84268cb72a743fe854e8c9316cc4f4453f8302059c29f462f93c229da316c74912c507e643083ca839307e40e44207840e308a310c8a7177a2f222f0c47d01c116b61b8862c89b3089426c403d93ca22bc5e484e90079001600286fc8a9f2a9c4f342c1995a0b0444f44b39142089419f44a38c2e128a1f1c23b07c612cc105889101521922277c1430ae513060d381b3115504f609e854f1121125e3c3893f0f090db644c83b11465027602e862306da1d3404e44898c46103c2df446195fe2c52098c7ef0261115e30b8629115906a627781a881f303e42a2444387ee1182097c64b025d10fe3fd878e88271b542db43fb880a122409286f487f319d422143f38b5a22821f2c0c1113d04be2fe812e8017078c0054383881e1d341fc42038e9a080a19cc213129a101c2e4431b899218ba158c70912fd09466118251184903ae1f980ea84eb17842f287bc84c70d7c18d82b0847f125c3a58488830f214431087f90ed10306060818711420aac1568a1c840f1a44612418780ee030403c82a910e61d8c44c8ab682f72a843b784bc818322640608187088e01dc03582631136261c11d817b0182226c0fd88730eba2ada0bdc2d102f6225444e8437073506263a1841282f70cec1688357112a22742fe84370e860fdc4ce88030c6a2bdc3218a96825f0fc44ed41278fde1eaa060c0c1113a061c1688895021504361f5843e8183030417a889481d71244383820681832254035865b0706061c11f8a790fc61fa419c807500f20624223817b0bfa0c9c0608a1d07920004327810f07960cec14a835f06960fec2bd855f014a0f942d8810d1142227c0c3833b069e227426080ea821b02a409782750ea6226c144810d024e18743fd802711ba161a1fdc383030e1f8c0c4865b0672030450e8001064e01ac106843711310436086878911310306193823b0cce030456e84d50ff6115c0fa85950a610ce61c180790cb61f8c0c4818710ae212c19c8895079201f4193823b15ba13543fd845701c222621c1c89710aa01ac44a85fd07ee1f8c32d889707060d5c49683270ae206240c383fb09aa04bc56e8a1d0002083421b88988707225c0c387ed112e15c42fe80790312061c19383fb09aa2b7450e83c900020e0c19d47ed90ae213c4114105820a226232dc06b0cb508fe22388770d5a08fa2afc7ed11290f861f0855e8fd30fdc44a465b9122226432d88948fc7228417a88948e6b22843ae8468847f1cd43a6823f0e611f7618e80b483e7132c0f940eb912a227c1a7889d088e200c4f580eb06ae22641d38895113a124419380e1063a084c1e287e08bbb1d4c2078a3c89572ad45598b07161200c42ee84aa8fb72ac4001c0310005152e60184ff1241084642b884b021d0596481860907ee24740b240038f5212f444b800315420842188c3bb0a960e92157c1b306220aba3ecc891158e1d1a3ebc6b10af222722f8c5f1130616fa3e6c145028624023e1c3f5084d1d7e3af82ee8f5719cc3d547b39142215c42a88230286225a3d5c4fb10ee0c2a301c40f10aa180a3d2c1450afe0f2a3d1c0cf14851d1e44884f1107e146a3a2c80500060722385c14b15b91bbe4a688948dd721541c446e191420b5c27046dd912e134452a85a50b89192644f81df0c910286450834f053e0282369c22511391b1e3fd83288d5f281c1b446979806307445d821f118a1bbc36945ad909611a449785ac8cdf183c0cd84ac8b2327d42c88c2e813b103c04e45ab914216ac19f44f9912213e428b465b885a240a323c00f1121190645084210cb1183646089cb1121180621683f30e8612441d8860108c117e610683bd11f117be30785fd0319) (ReplayFast.packedGroup 6 0x15c17a88a1028622643a180b1086e200c10d88db08d6119418e889f04260f1432986fb149a1ad410840ad913222443f783dd00ae1d0c10d844b015a073a05dc3e70419024656f883280e31ce4316404d809a2ada036c7ab1805015e44d8057113a227c0ac806d00b215f432082250bfa0f941f5823511320434240868f0c5a117420d81fd14e901be44b8855029d015e2168071113e15ec44c8a99191610ec09a8053028a22742bf88a1044a0b4415682ab039632f41a78ce90ae22bcc44b8c39181e2fec44c8c9d0bfa226c5de89d70b462814037881f14321c5412f89e7104220bc44680570bfa22740a28571112e15fc45082d105560ab444d806f0b4628144eb8763039630e46078899193a022404b89430122051444e857f11420b4444c85a8812314ac5458ba50ae22bcc14d8715111e0dc44178439197a15fc6748bfb1432120c36f875b15f613a40e88a8315362ada02bcba5087204bc44185a9115e2a2c274869b09061b7c5528afb0b26306c45d821f00ae024405d83ad0b6e116431682c1086603ca09ac0710af6226444f8145113a15fc54c88a105a222442d4412f813204ba037c06f026a29020e8cbbd11362fec5d78413178a306c10488bb117d04d6112806f0c5a11b2011ccad058204d415f802280e3227c29985fd1136117c44b885500e2227c44d845f0526227444f834f1136117c299843b11322a640e8842d113a089444b8855029e1aac2fe868f07ca25b43168a29088e084c3298a6280e32284038871d10e61d7436282950dba24c202bcc9d100a14ac02b41d1844a225c42a85fd085a1a3c1f2862d09e6111c3a985dd030e01a420786530f221bd44d685d103a21a644cc87eb1335117e299845f113a10ec44c85330bfa089426b831d0a6207dc0fe8861085a084434783e50c5a234c223850a8a63089421681430d1e0f9410884f30c5a0b34223850a89af226444e834f044a050c1088a2909ad117e45088730eba117c14a8a6a8a17084c329856089af14bc07285370a62083221dc89d087615fc44c8571112e051444f803905a21d8c55c446d80a2135c2368aab103910ee44c8739087614cc43b850b0ce61a04055873083b72bcc0ed4647818a01f2241ca1904b2275c34d8569105e0dcc029889115121b7c241403d886620bc16f89e90079190645088730c810dce40d83728c671754319450b8af6142c34044b783f612da315c89d0e86078c38189128c4f08941a7897a8c270e6c32184b081f3227435880f88bc707ec32345a380ce0d922c5c7390ce61cc222ec8a1069e2c6a1b9caf315f611741b944978c4e07c20bdca8302f620ca209cbaf0825076e40d81da84370c9c070417d863a084a079cba5177a226c56d8bfb0f720dcc3ad8aa509d220cc5d781f1178a05f40798ab11242086c001448d90d207aa209c82910fd03be6568caf01de14ac3cd841289072bcc57d88970f2a0dcc0bd845d95b61ee2079cbfb0d2d02c605d80b101e5111e05d874e849b0ab4126444381762432219c3e51639107625c858a86ef184c180865c8667161c195ca9d143228144eb86db1049097e50289d70509082661886ed04b6152a0f8c9c70839076e57d8832838f0ebc12f41ad8d5a14820d4c76306ed05fe5d88bbd06422f14601841f183a22ec1bf8709186105f65d287110a06107434b40f982fe2272079c5fd088501363fd84d310aa2214293804d01e62214195804d10e6149c2ca8159113e1d8c42a84d301f22284329849703b615ac0be85610fd105f61198063113903e64a6889481e707344a6889480c70d3c475404d90e621bc43b8899110a149c42a84d30ff6186445088690a0a022407c804d00c60d9444e83bb0a8a06b407680f30ab218ac0be878b03e222b435b870682fb1f1c3d6885880c718642238063081e0eec24680f30a89013644c887710e622841f2804d0c5a1d0c369404d910a0cac1f28899075a141430c87fb09a603e42938ad1111605f405d81a90866178c02684550b4622520d4c899075a117444a417d9132134c28286190ff6215407c83ad11161e2c44f84d3010a02443fd861903522244282854501e621cc4378877113222141958527035a0eb407c82d303c622240448ad1114221a40f88209113a0ccc1a784f30a32193434987f1038e1eb439d8235009a05f424185a308a9222e3e387ad0d2508262ac88ad01e6141430c87fb09a603e4044874b041103e606480f89113186414685dd123a009a29cc3c10a710cae44c8677065522162b8889488f72ec4388418b836a186c0c543c7909a11ea088c08502220f1a424c9d70ed5209650c88251091220e52b8898811b023444d442390be108a440c3710cb62a2a2c3ca9d0b0d21fe20e885f977a2f120bbc895113a0fdc41883ad074e05da3f9c1fb06261fca42dc20f05e5214e0da861d0315212640d89b90dbd103615282f887670ecc44c437186e2279c20688e70b5920ce56d889515061bf43d48af30f711aa650c86a888d3108423446a993ae1b6a34ac7b912be1daa0b9c40502e514e601b85388b831c142e086a883ab07440ea8694905f2084350482d80361bc212cc25913ce1034473859e8b0f15a4553840d0cb62a2c2cf43d59116161a16fc7151042223435082de830b13243c58799030206144cd83d487c7160c1f142858ad20a1220ecbe10839))) (q (ReplayFast.packedGroup 6 0x77438b8259091d0126448889707262154207889b001e227434789370e9a1fbc44f834f0256224444b889f113a035c1ca834f11361a3c395872504060a0c32b804913c228340ec412b87f6000411582ab03be26bc34e8145025606d40db8a1103e6268437789f70e46073a095c897081e2154110889d0d1e22441c989af126e09144fb872302561022122c24711221fbc4368867113a143c13f8263048a04cc1b743fb912e0e4c42a840f1136003c347893710e21d3416b82e90be2062c0db84cb03e61af44fb87230e5204ac1fd877b0d821b0c1b787770dc20ada204c88709a507ce44b840f0e9a180c4d7889710aa07cc2df42598c2a1894456425791221fbc090886704ad07e6611825b03f1052638f814904b10f86360840887bf26bc3db439f81ae052c17443878c220b6c05142838726036c06b839511321fbc339834f03c6077c1cf89e105ae27dc11a8a291386283a131c8910e2e17a438785630a29028e64583de80b7322c131889e801f016c007867b1131016e02d8891001e0a0c42e80a2850722842bf843c824f1d141c340a3801e225c2b88293113221dc051811080b7003c44f83e10afe0a0c02d812711310a0e20f889b07c2003c06e889d113e147c42584450afe21d42fd84fb0eba10f414180c1068e160444b82770c6e0bec1a982af0512245a20fc00f024e226220ec8b70a1a0d9a131c2630ade218c0a3835106d50e86645889f182e097c51583a1157632444658a0902ee3094197871907df051c35d89fa876f05dc1db4259828e0cba0acc25912be05620fcc413175e082c5e2821f118a05dc197814710c632d455d8a2b130207e46128c170e32152a1f0c89f113a003c1f080390506225a1f0c00f024e22621efcc910741043645a8981043e04321dbc3b7065d0d1646583448243224409084bb07c20f7a19ecc91058e098c2b781d706790fa615a858c87cf32d41b583b790c6051a1d0cc8b113e098c2b78863028e0cbc1a8c35111960ad41728c9c870f28244318c910add0e1665a83819922098a1bcc98106cf087c51588c515760d160eb8cb5067b0cbc43181a885b730b41c242c7870e231a15fc387194d0ad64f888c684c727c4653425f983a30ca105cc1b117107e660d8c3283cf1c5444641d799ce21e20dfcce710f906a66738ac282ef33a443c414999d221f20a3cce9158504ce1598366826304cc44d412b89fa097a088c42f0b15040604b811081e71c042e040c5921605da059c469114102c626c88a0813b02c444e408f837e098a02dc2a50351016602c805b0139019e01e860c80c7032c385403d86e21b7a007c00f114215fc439865907ca11c444d403b82622242015c3ff093603ca007c345001e2174448400f91320d1442e80c50fde0cf43af889b09f617ec1a28327001e08c4117803b04760f24033803513c200aa01dc7ef0ebe17ec193889f043608641d48a0d10c2082c27c80a901ae02ca007c0c5067a226c0078cbd011e32741a283271916227c01d8601067900ee01d857b0ec2107201dca890eb20a3450c82590ea60a6c3f7875f09f617ec607832704360fa454c83a9020212b41098653007600f415682ab03ae1d24095403d8ebe0c9c1f481010a562a6417a806317f200f2095c7ef0ebe13ec2fd821b02560ea4256825e823b17541ff40c5868a217419e85fb09f607fc06287ef0ebe04740a3876d042500f64418ba50ebe13ec17a8ce90e1230e410d812b04be2ef401e862c828f180419e40c58fde259a047c899068a023c42e8890811f0cf417a8345113e226c18c8361053e023c44f829f05ea018c15f889b001e1fbc2fd83270ebe0a541b081870d6a08bc323811d02420de40628219088219dc5658861073a011405a87750ef223f2062c3270b2a13d410d408f879623ac04781470292261c16d8066811f0cf417a8345113e226c18c8361053e0f2c475862d028e05244c3808f018a0b6c3f1408f853e1e9432782f500c60afc44d800f06321fbc2fd83270ebe0a540c3811d0242023c14f82f511d61e9444d8327058e0ad40fc82190b2a086c20e408f8f5e195c0f381f90432165410d89a7097213d42af8521011e13e43b8877d0d9619b433f87de86f31dfc3c0856a85b7079c4c482c705b50afe3f785fb10d20afa1a2c33d00d6225c44d8571081e186c3c888550526061c19388990ebe086c54c829502562b2c03482cb0ca6191435a803b0c5a1d2c4cc86f310d217fc3f5880c867b226c347889c850b006c3a24159850a279a06cc1591241023e04788fb01b2084a126c24d113d028e2fe85e70a66028a037c06f114104d66458ce9180a30746188a2b13e216bc64889f5026a30b2031c8a1044a018a00fc2b3003d0cd619a888d15b60de2160c94d06790afe3a0880c84bf22643f783a1089d082642b810e825f10b404b812e83a31fec1c0408d90be107a00fc9db0932024a00ec01f003a02320acc0850112220a0a7c0990136220a00bc015002e023209acc0f182d04365158ce909d904061db821a81e717543e140bb86b60d12055c9f70175028e05580a30bed02c61f786b3080102b614f862680fb22844258a7080af10b402b406f80fa043a02bc05711321d0c0588533015a225c2b8806f10aa1aac109864508fa12340c38293081e2a6410d879105220402056c05705ea2284056885d0bfa) (q (ReplayFast.packedGroup 6 0xe5444f834f0b56043c0ee8b1d197a2fec5d28899140a207c1cf8a5b09e2303c54e813311222a2c28085071042121c4b585ad03ce2864199816302aa2b6c21289d702221d945798b0700ce080c61c89e915062ac4084439f912a2b02084c621175e104c26f84e902110e5644c889d044a227c1a78a29156d007e028801f0b090e1e50284df13ae092a07bcc1701ed097e41e8590805f00bc12f4369981e082a07bc8b71412087c07b41f9974a226420981f9021905664eb8a19140a2b940ac833285771d344a342b985720aec50e831685ff0bfc1b44245848a22721bcc64b0f320de21beca1d0c5d098e645852b1106098a1bcc7930c950dbe3b48896829b322c0a6889e86d70a94475431783f613ca084cc8b0416087c64e810884af252c10941cf885e0c5a06cc08d01b2073a12acba511322ef444d8c23184a096c12a871904ad0426601810886d309f41a64189913219c40c44355993a322c44f86bb09fe14ec20e4049837e210c02440a3978a028a08cc89708fa21541d383ad0bc216542688118814732745de889b1916227c08680a3195a32bc49082ed06a909a603281e683b3300c0ec405b81e614f200bcc8b113e125c5d78981178a28ac02d8abb1922232c5048177182e0dac60181471242218c00b826886bb16543e04121959a1404283842115a219642c7812086ab1e7c378430b83f60ac2084cc1706161434084433d867a0832158c075051a13ca0eccc1703b1023604682b086a33274645808d0416043410f830a868b12542e342b184160d9c0a582b113010cf632a83c6863f156c18f432581ca0382185cc9d1846096c384897f07410c1e0b880bd073602d2174c83b070d0b8654c824285b71d7c090403b89e2181c2a4803a85af1d2c37c42bf95a2113429340fd982e03f2155cc391916227c64e875d0ff6052c6568caf132e0bb43a288b7043e03f46078c168443281450c822081fb097c5158c8b113e32740a58cad1576265c07e4283940a1aa2138c3c10cd5028e645889f113a2fe424b8c030416305c10f825f1456028c55d8a091196308c612825b02ee1c6c1f7832e84c7164c1bc425989e2090c54c83b5099a14442a04257894e13fc42d4249938a108a064c37f019108ae3dc89b90455091e2c9810c83b328ac64588b714120dfc0ec4245878a1592115ca05109108864eb837c84071ee44dc876a83e712444ed41dd80ee01e41fe41d99916227c64882bf0ade218c0d48351065d073e1058bfb02960d9c60189811242005c0e4418b90e619620a6c8b71412087c19e414b981e082c60b825f06cd04ce40f8880824f22844278a70801f209c350400d801e2b0400680c3148504861398acc81bf120407282e081af2aec07e40498e3e06a419740119122182401d400d809222843ae800c8013211c004400d801a0124093400d81be004c008800d001e01ac06b8049114221c41838897133e22741f6889a81bf003c03580d702420124450854301be0d5403e889d01b6226c4c383ed010e2882093c8a110962024358889d04fe1b2406d806b12c6226a090c0491142003c03580d706aa240207ec8cb068a075c6568caf065e0bb409381a881bf04fc53b40d781ae226206dc8a10d7e21c43ae83f281af036c06b40dd935e0c5a06dc0df01ba0124450887111221fbc339830a81af04843388049114219dc52c80d710621ac442587a681af07fc03580db01ae03f444e41219136012445081330d6220c444887ef01be0374250806b01b6238c06b83ed0e6a1d743af87f90fea01f44328a59028a04841d487850802166c28b413380d6036c06b889d072e09fc4b1889a82432244380870507a20482095c4df0ae904265158abb116e282410f8c911196328465b83b681ef0ad46488177057e0f9a064cc8b1806305c1c780a315760b6c465883b02ee0bcc1978ab1028e1ee443180190aa902ae0338a8281170c94109404f997a218a024c899001e2b040d7814305d2030c0078049158206bc0a180df009e22443f7867301ee21b43a680db01ae227c03583c90b6a1e141088257144a0f7433986ad0e9a1fbc3af80e107be0ea433780fa809f003c06d80d71582050c44d806b0792258c04585b48093012442e8ac08093226444e800f009e050c0d788910092226c34786730fde03dc17440738d7a180a027c89900d6003c024889b113a1a3c33988910fde03dc44b8393113e0d3c02782e9031606dc0f986c10d7e1af436189f706de1384514867c809f22741a787ef11361a3c3398897072621542078049028a0884039821913ee180c13f8383096a26bc50780ab044a1cc409982130e6e0ebc0274073829a052c44e834f0fde1a3c339839310aa103c50682d7072a00040ef824701920dbc1ef830b0bd201cc0f4893a81ef037406f830a81930fac1f040498092227c035889d069e003c0cd84ef112e215420780c30a26226c347874d06d2042451d81450b7e284426881f30d861ca44fb89a1043225341ae865303be24ec3898246809301ac44c800f113622740248143119211240d7839f1122036c278868f126e09c43f787df0ff50126448889b113a1a3c49b8867112e103c42a8393009208644fb88990c06143c1c187ef135e0834055811504fe04cc1108213075e227c1a78225009d01260248898809f2264207874d009e092435380f70192) (ReplayFast.packedGroup 6 0x227444a80670e5e240c54583711042079c21283f70e861cac19887270e12303c5fc8c8b177a32f444b8af108c21ea431189e90c422a9427488b500b201d456d896b15ca06dc0dd81ab0ba62a745d781f10b5a2f144c0837f020208c41178a07112617bc0ce85bd0226116c09a83410fda0d644e78110820322743848c0f17f2227c14f83430b560d8c1ab834b0202044209ac1a50b72190c3c44111843a11dc49087b918062ac460b82f305d1016644b874307ee016408884c709c6122408a84c50fd9019e44f829f05a2227438488990e8622541fb8bf919162ef465e8b1d174a281440f8c3904ba2b5c1b083cb14f21cb450c8adb10460e74118822f008a0cc44eb816500ca09a40ac834b140e02dc23b8a8b084a1d9418a866700f2019c34d89e906fa25ac4198621154a2a740d9824903e2083c10e832105e605fc09a414990c6097c1c2413d956604f455a40f78ab21b5206ac89d0e8603e200ac015113502ee44e83c50e860fdc4a482130466193c3f04039913a15ec3098a96802f0d5c3f04015802a225401c82f5002d00e644c8017112a005421b85fd0e8600e444883b10ace226444883b107ba1fbc0c4820c81630d8414f80b1073a10dc2fe874307ee1cb431a8643152e12fc57c4039913e005444c8017112a0ae401c80bb044a08443af84370bfa1d0c1fb84bf025e1f740fa40bb8e860fdc19880958ebe10dc2fe874307ee12fc097817d03e900e61198039054a07ec0e5864f0c5600a201cc43707360c743af86b3052a2a5c0f586690fea1fe42fe874307ee10b425f812f14d6200c53e821308ce11bc32983d2802b226400b8895002a05944484015913e005c44a801510621ac415c88990e860fdc1d5803906020a9406881fb081a0c2418a8029012a035411b80ba8073120444c82da802b226400b81cf058a2bcc5d28a05103e226400b889505722b5c0b28a8b06e220840f38a1913ae00f43b28439163a27a4310869b0e121d0c1fb8c39113e303c0f58c8b002a00e415284b705fa07ec5fc8a9d193a00a427487fb03c618ac45a8357043e1dbc3d983310db2165c582870108ee076c1258baf0826137c4c08c031456305c55d8a09119632442b78ca1029232c429582cf0c0a0a6200ac2b9002e2b5c44c8895113e07ac3a183f7197a03dc00a81dd069e08944b58963067e28a410881b5034e06cc0b0827d04f20d6c12088ab01ca1fec17f8b05019e0d2412786b3081617bc11f818515260c8a00accbd01ee32745028ba50572005c3848ad713ae226444a816515160b145798c39113e303c6458a19007a2bec40f83711042079c3b28439163a27a4310874307ee2fe427488b5043e0d3411983310692267425e8a83177a00521a6cc8b0e12303c5d28a05103e22640b28a8b06e220840f389d7007a1d9421c8b1d13d2188427488b5043e32f457d8743021e0d3465e8c0f0e122c7444c8743174a055458380e505fe2a0c214899d177a00521a6c96b0862267456d876b0dfa2ef400a434988520d2207bc899112a0ae400b889f1916281456b8a1913ae0594545803d058a2bcc57d8ba5103e0dc441081e70eca10e458e89e90c421c243a183f7015a0d8414f8bf911620e7456d872d09d208c4117849d0ed60e6450386fd0cce2ebc209837d01ee2a74281847704950b1600b8899039e0ae420788951132005c3a183f7113e0c0c3af82c5054a07ec01480e503c618ac08a83570a4e1dbc2d0829905950b1600b82b915ae28145d287091432275c44c889502ca2a2c3d48c39181e227c1818bf919162ef440f83711042079c01e876508722c744f4862109d222d410f8743197a0d341b0829f11621cb4118822f058a02dc10c82fe869b32741a68233058a0d244ce801515062b6c033434d99162e94502881f06e220840f389d7007a1d9421c8b1d13d2188427488b5043e1ea444c810f02c625ac218899d002a2b6c055434988560bfa181c1dd069e08944b58163067d00a606883010052103217fc75f04e60d72160c89705fa1fec2ca86ea8573225456040f798720a7c17282d1181e2fe44c08c03145603da136c0cb0b110976560889484830d3c12084e6849b134c31182c082cf2bec00240d581a20abc0fd822509ee035415c88ab0606097412640d589ee09b413e805d8982286c4554017802e01740fd889d044a225444c81670216227c24083ab09ee080c44883dd01a9080e068831504050ae60fd822509ee0ae406882af03f6089405d8303061222ac13e824d833a0d32101c0d1055e07ec1128631054a0bec1ad88ab033a0bfa0b3c89d00ba072c44f4111933a1b9205dc3490175005e44a8ac0802b322c44f8413002e260400a8a2b0da20fa2084c3eb1329017644e889f069e225444c810908ea0444056884b0eba2b343fd850909e21404283889108421204582827315321a34000805d0caa26c41bb81e30d161a1c34489250f0609340b383790a52148c50e83db0bde0cca088c109112e225444c862304060442199c21307e2106a088c8970aee11d424080df01ca118c1b78a990f7a10842e885cb0fca1ffc46186d50b7616842d381108407225c3118109112a22642808507084224a444b884f0aee11d424080df06de2c1454c88c30ba2172c32e85a10b4e1f9c3d086d50223048c254894c8213227444f889905a21d8c3e0889d044a)))) (q (q (ReplayFast.packedGroup 6 0x90c2408a988037226444887ef0c1206e402c40199136227c014889501220054240886b1022205c4078899016e238406780cb0b12039402d80ad003201dc50e8a0d130e00040ef81750419006644c88950052005440b809110e22a5424080b70186039444f880f10d6016c05687fb00960d3c54e8283019623842c48a0502660cac28489d7143230e423a88111026206458e896b00e2258c0da81b3034e09e41738019041a133c1e180bd0f161504054823d07e2124420281ed00362c7450280b7018604cc0488015005221c454a832b113e226444a880f102e21ac02d80ad01ca12044098811187228644eb8a9d05060d3c4b581a7009606cc06588e10b12258c13c82e7003208340da87fb1032133c3c585090a8207b405e840507e211d428c8753079a11fc09486050b61006e25082f10036040c1d9841b0c0a167433a401b827604dc0f040199916030c3fd8c9d174a207c099882103ce10943b289e90c422a742848cbd1132000433882ef15a2270c32a8a070942090c1788bfb15e624940238687151613a457d8bd3000a2ef45d78413178a0da4490821f180623140178a2b157632d416a8cb11942324412f82f304962acc00c801b01ce078202dc0c30a1211d444e80d5018a0fdc3a183ad077610c4200841b12d618140da89f900b502de44f8029112a024400a84811022204c40b880f1132039405b843100f201dc50680c5015a08943fd80c9041a08ec2b08a1d130e187a05bc091002a00a44388a95113222544098811113e039418a848113ae286461c886b08ea32f440c8817101e2c745d28a05103e25ac2f78a77031a214c0d98a9d02660cac56d819d050620841ea85b300ce27a45d786211052108c07580ad044a01c44b187fb04f20b9c64580b70ff632745d28baf113203944eb8a19140a1f4428084f104e6038454589b115a219545fd864b15e61e0c20985230a520da455a821f0496231426f8c03005e28ac55d8cb505aa32c46508c9104be08845838b090bbe12f42eb84a4816f02dc44c8c8b0ff632745d28baf13ae11d465e8a050ce20bbc4d88ad1138612841218bfb0c962bcc34587e70d0e2a2c209841b17a60da41f88bbd043e11dc1098bc5118a092c1dd83db12420bcc2ab8c03107a097c103802f071e182a05bc20d099e02f43c5854103da02da075c0d500de009a064c0010caa28744038782818b011403a40b787e210142d885d50bb604a416b88ac815707540e0856a814701c444d4091912a2b02047c2910b7607b41ed4075913a0a8c1fb87430c8a095a037c89d0e860fdc218891d0bde031422a404187e207ca014c0291132224444a8041113e072c0b2889c8053005402087bf0f961f4c3ea87b5112a226444d81fb113e072c152894505fa22743a1802901ca078c078862b06ae1dbc3d984b10b2e0c1c264890f0a7e1e2a02cc899076218241b6833280a72ac4255824a8083226c44a8899008222441ee889f00a6089416881dd0b5201c40848a9880a7010444888951132059444e4041802a225444c8059113e01d439587270e5e219c4368041044a0b440ee810f0ec625ac42b81b500a62b5c0d7868505761fec549878f042613243c1878b0caa0de4562827280a72254560404b84fa067416c4041802a01d443688670e5e1cac44c87391916016464e8bbd197a2c7444a8ba5140a207c44e8bf907ee240c54583711042079c212804b15ae2864607805f13ae1a14384875f066214ac01e84bd0eca27a431084e9116a010444f8709181e2c745d28a05103e226400a872f112a240c54583711042079c2128ad71432275c01e876513d2188427488b50d0a1a6c1fb872b0e72322c5de889b00a6030c43d8a770ae601e403b826704c2183c0ce85bd15b601bc506833b011e1474048835b0b722ebc209821d022a2f144c0892115e60322020ca9d01ca11dc0208baf08262f144c0837f118a05dc197814710c632d455d838f182e300c490838717a62bcc148840f10aa0454532404b912a22741fb801500ea21b4433872f0e56226439c8059112e10d43af833110aa028c3fd862309a609cc2df85410d46101c4a68949047217142a8859501e6012c2cc88148147225c42a889d07ee1ce4198843501861a14207894d01d6054c4a480e1099616f40c985be80eb227c02c8bbd113632f458e8ba5140a207c61c80ab15ae303c03a822503ba0c0c087896312d62bcc1af835b04fa09e40d781a702aa08741738a9d02660cac583800f05be2bec4f488af15062a945d78249178a24841a8407595ae275c44f8c0f1432322c64e8bbd11362c7444a8ba51132281440f889d17f205943848a8b06e200f441081e70eca10944f48621154a13a403a8bf9163a2e94502881f11322b5c44a889d02ca2a2c1b8882103ce109450c89d7007a1d944f4862109d21a6c3a18c0f177a226c02980c314ee15cc218860f15b626744698091016d01d654e80a30082006433289790da201d2051cbf9177a2e9444c8baf0826028a05bc52b03f102ae44a8ac080eb006400d866503921bc4123406781221ff42558a8b0155016600a88951132227c14f82d1113a0fdc3a180670e561cbc433886d00b20d841e5839d046208bc1328267133a10042908a070c5e02dc42987050bde29f420d87f7131a0f041614059963a2e94502881f1132005444f829f05a2) (q (ReplayFast.packedGroup 6 0x9cc11d84cf07c60c3450e839711e607a200fc1fb129e277c4a240059132001c0148a9501ca228424089d714322c745d28a05103e32f401c884b0ff6011c02c8a8b06e21a6c01e882103ce00c43b28425125e160c2bb8a5901a627a41928af30caa192c3108bfb15f61e0c2748005175e104c00f80c30a5a14bc53b843112a1007e54e8bbd178a007c0374031940a00a454a89d71432226400388a1090200e402c8a8b007a1a6c1b880e5008e1fec64e8cbd191630e444f8b1d174a207c03e8bfb00b62bcc41782df15f6303c4f480050c422ebc20984e906d2087c02b8039000e01f45fd8b1d140a207c44c8029152a016c450848100b22a2c1b882df174a20bc4f4862109d21a6c57989d7143200f457d800508262ebc6078c9d197a322c61c80c30ae629dc56d860f086208ac02080310c2e18a4077804c8063228444c80e5008e009c402803080af2a7402b8cad195e0bac3ce81c3049601a202bc369197a275c502836700ae2604142879680df300c155406989be300c07e40598ff60162023c7fb1096132402387828063327444c8c8b174a009c295814b1806140c558803106aa2ef45e2405b8ff6228442580e508ea1204311840f14c62b440e88121057e134c0238273067221ac547864b075a0eec3c3874b011d00e665e889f1132001c0148a95006e012c07288a10902275c50c8c39163a2e94502881f05ca26fc1438a1d181e25ac0d781b3034e2a74099832b050620843b281e7087227a43108adb00ce2ebc41484230072160c2bb8a5915322bcc3fd875f04862fec5458413000500e65d28a05103e04cc41081e706561d9421c89e90c42275c50c8a9d0506019c5d7882908460b9465e88a10902226402d8ba5140a207c099882103ce0cac3b2843913d218844eb8a19153a0a0c0338baf1052108c0da82e5197a228424088990f52049c0af815717f62ef42098bc50ff6149c26982590b9a04c4601802f182e28ac0a682510e8a201416e80a70071016e579807d0ff62fec20980031516016626e82e08007322c1b4821f0506286411589d7174a281402984df180600bc60b8a2b056a05340eb8c23184a096c19782970e261c6423c81a9000608840a44057974a2ebc4148cbd13ae2264502808d0a06014c5458165009b2ef400a4039863e02fa00acaa517f62ebc2098014806f03944508481113a0fdc3a188310d620e2c1ba86b90662202c200886b01021b8c373803f01f20314325805b077610c442984848053001c45088970aee2402005c7fb109a074426987210016071200fc921105a0e1a00cc0990015005e45087d30ce229641ba4015978a0362005c5770499001e44c8019112a005444f800b10e60b4444e800701360252005c007113e006400a88950ec60a7c3fd84c9151e0604495800b0ff6015c30e8544801717b42a0400780320054439889b0052226400c8895113e001c0e5889d086e1d0c1fb82a50bfa07ec058800b085a0062005c9030226224401c8017003e08cc118822f0962002c066401f8c9e007a014c007113e072c44d88970032186444c8895000e227c44e847d0ae210dc15285050bc600a448182c1112100a600c85f50029007e0428099155d001e44d802900b2227c0348019002a21cc11280a1021e0d6c1af885705a21d8c43b886f10d224ac65e88950bfa2264097800700320f9444a8059003200544398029044a227c0508057113204bc034810f10ae0b44156876310de21a443b85fd00e216dc10986530246007c30e8925068a2542003c04d19160f945d28a9d066a2814099800f087218743fd889901ca220c64e8c0f187201c44b185b704fa09e440282130a560c1c32981231552074c5fd892505a6171c1d88007151622ac2d68bbd115e13a40868593154a04f41b9401f851a06f401b801f148101a600c85f50029016600c8015112a016400c85f50029016644c886910de22741fb87430bfa044c1e288030c96048c18787e10ca619142e383ff0d3e19b2014c019112a225c2b8801510e617f444c85ed0bea227c014876305a222741fb87431006044c00b86ab06c61fb411985b88053006444f80c1002a2254439889900b20b441a78225053e0ab42598857113601c444c892b112e15c42f6806f00ae179c2fa88770bfa0a3c28c84f3130e08d401485ed10de21a444b857111320a4c2078123041a1bcc31f899880b3005400c85ed0bea227c44c889510e622743a188030bfa0fdc089805906ae20d40344017913a0f143a183f71292084c00b876e80df1fec1c44069913222743a18895003217f41fb8113100627ac44b8571002a21bc4348873025e192c53e864513321eec4a486b50b56046202cc89d0e860fdc44b857100b225341098125022e1b5c2e182330411016644e874307ee0e6449c87e0805316dc03440199132225400a80291026024400c889f1022016405680e50ff61324023878280b3006444c8895002a00a440b889d0546190c0728481007d011e2408655007d006644d8899008e224444a801502ca22741128029102e00640fd87ef0762182440887d50fa6006c05587490c9601ec4ed83f10e8d011e00c8091002a00a444a8899113e203c40b8819008e226c112820303f621c427b40478602034444e82a30c8a1d0c1fb806f0c9601d408280a9023d006644c88950052006444883dd0ff6) (ReplayFast.packedGroup 6 0x284c21f4023842a2ef401140319142212c3ae875f077100be23d806c80531b344878328803b00740a787da804f253410984c70b91007e658801e80472a942c9898106fe2314005832f028e005c55d8a2b071e30e460b88770a762c7448440218b2623144c0800b14560cbc55d8017028d00660428018803f32dc38f401b996a06fa00bccb5009d00566488844801732f40bb400986d62282003c751001100165598ab50272197a001c18b1141000644d80050006000444a814311421ac4418814510961e9a001c001112a225c00287cd133d00060008895000a042c45081431581000600287cd000a002c450889d027e0504000800307562262001c987056100064508007112a2264240801f000a002c09f81411132228400383ab130e30e444a80df090203944eb8a19163a2e94502881f15b609a42128065113e32f45fd889d02b2012c3b289e90c4213a40008bfb163a2e94502881f000a002c56d8269084a01940ac876513d21884274813f0282226445080070756261c61c889501be12044eb8a19113e11d465e889d028a0b941438c0f143a13cc3a98009002e2a741418067175e104c42580591516000c5798623081e149c228870d0b9a173c2e583bb04e6084c50981230035000664e804700b2322c545869b00ce2ebc2098369043e303c01388991142001c44a8c8b090201644258c9d075630e40728cbd113a00140a28ba50862060c0bc8079143a0e5c00081df041a09cc1e18561177a02a40f48015195a0af401086d100461d244ce402789e60a241458027195a32bc17382ed032e04e43a285431302030c5158a9d01ae083c0954027997a2e945de8038803f0164448401b8b8e10fa00bc141140e0c6401e400b95822252003c007000a050c44a8ac0800f001444e802900a604fc45088950902051444c847501be039400d8a05103e001444e889f0052014c56d8269174a22540fd82b11142042c58e84251132039406f813f181e01940a0848113ae286461c8c8b17f6051406882fd0602012c0ac8c9d008e1d9442589e90c4213a402d83170a861d4c144828b032e0b9c00f800b0052227444f88a1112a07ec1588481000a014c09f81411132037c07280d106020bf4425805b062e0a2c02582890216150c0cb82e717f6281440f8adb04d22e9458e842500ca05643b289e90c4213a40238c9d181e275c50c8c3919160c4c3f984af054e288c00380ff015e056c0a88a8b0e8a1bc45798017160e0dec5de88b50d2a2ebc2098bc5043e2ac44c08921118a0bcc5158c031076097c55d838d192232d4024400b953a0a0c0338baf08260da410f88c500de2a2c0138c9d113e22840638bbd0015009e3d387cf004e0f0c2d2852715e608ac0174027912a2284240889901be03940378a8b0ff632740858b1d181e275c5fd889d140a00c4579822b005d007e01481fb113a0ac4450889f112a12040028053027e050444c80df01ca034418082fd1096016c18b87530012042c2a1860f17f6281440f8adb04d22e9458e842500ca05643b289e90c4213a4023847513ae286461c814500760bf43fd884b112a226406f80e5008e0c04068810b000a050447481fb06261fcc25782a700f2151c01a8a750a86010400384d5003e1e0c3258213042e009c1dd863b00ad00ee54e828300ce2ebc209882906d2010403483ad004e26741dd84930c2e1cfc05182290f4e20ac0268756803722441ee8609007613c454c8421041a130c008801b000215343a4873f143a258c20b83470f4e21ac3ab406f8ff6212c26e84f10842083454986550e1a046c23987c480d322844258c9d181e20141098263018e2a4a02dc1fb00f228741cb82a90002077c0f486ff05f1015e29283da80a72b0444a404d860a157201ec0b90a86001e0a0813f11d203d44c24005800e001444a88a1021500e6105801506ce1c244c0403785121302002c005112900c61e7833c805322841d58898800b001c45080050756226200fc75d0ff60732002c00711421d74002401795e628141b88a190d3600f40b34005800a226a005cba517f6104c5d78c8b11322f1400a8cad195e0bb43a286f1130224840ec40059132001444883b10c12001c450847500760f7427887ef098600442a6848101ca2a64210801b0e7e105c05588090fb2192c43583f1080a11fc36a85db084d001600388a100522a54240889f1132039401b800505fa034402387fb1096007c018831710a61d4c004800b125e160c52c80d30166005c21086550ada0f6432587d50f6a24940f78415075a0eec33183db0d26155c07b400b974a28140148a9513ae286458e889f000a007c099832b153a0a0c00388a109022264072803700622b6c0338baf12d606cc02580d1062a0c5c14482e70ea6303c429881f1042079c3b2843913d2188417e884b0ff632746458c3900fa2fec2748039018e1f3c549841300160da4579821f045623140178a8b09ba100c3e24039913e001417e800700fa2fec5d28a05103e00a400f81331042079c54a832b0eca10e458e89e90c4213a454e828301a20c5464e8899006e012c4eb8a19191630e44b583170366303c1448adb05ce019c5de8014805f2a7402984df180600bc60b8a2b157632d40df832f03521c7c6588ca11922097c12a8a0880630bf442581fb01a21fec180807900ee0aa417c80c9041a))) (q (q (ReplayFast.packedGroup 6 0xa3400e889b00160b3200ec213060e191410c818f0cc2104415984e68037000c44d806b002e258c0088143003609ac0fb801d0342020c021401d800e226c006806b002e006c13581fb0026227432780030016226400c80bb002b00340018013113a001c17a889f11620d8400588990286084400486b3002a1ba42b083248037004c44e800705ea227c327800d0022000c458835b113601ac00b8963050209ec1af800b113200640a180090d661d4c14688f50036034417d805c803702ec00ac75f0ff6141404c83f5080a063c1ae8a970cd617d42f284430915002644d806b002e22643168013113a002c00680070a0a005444f8013113a226c035801711321d7c003800d0ff618b400585050006050c00c8009063a0c6c0fa4009830e084444e82f50a420f1407d80b506ae20dc41a875312321d2c0048a2904d607fc47e87e7005500663af8505064e0eec1d287d701da2a642fc40178026227444c867b000d005644b863901d21c8420382f68027004c003806b1136000c1b28535112d004e0018143000e01ac44d83650022066c44c889f020e0d3c5148ab903f6034415282fb04ee06541a9803680171874003cac10022000c44f810700261c240038c0f163a226c0cd806b001a2a740a184870f46192449189d903221624482810f143206d40d9816306c205841ad85690b0e003c16f8c9d043a27a400582e308b9002e5fc88991916002c3af87fb10ae1ab43a682a100be00543a68a8d07460fe200ac3bf0992289c0b889d30bd60ef43b18595014a154c327809d01ba219c3aa400b9872258c13d8ba505ce188410a821f118a002c1978147002e2aec51589810b262ef455240138022000c0038ac1113a089403581430f46227c22e8013005d001e00a8019000e009c44b40198006226c008889d0032006a00ac01b00d6226c0018011033600540068143090e248c0c881b5003222744188899008e0eec3fd875f0fae068c33c8950800f20c403580030022066c44d800d0286192400c8923032206d400388990ff613243af8a27159a17ac4e983bd10ca03cc04e803e8037225c2bb8900803301ac0a189230c920d944388acd1131000e0018897114215dc48040039132000c44e80e50061000e450889b0022066c035827f08e2036c4b18223044e281c2a184190005005619b80388023004400680411121004644d800d112213c400887fb072622643f78033002a22743af885514ba103c08a839b0596299200ac00d00d60054006804c802b0d942bc88a10aee1d7442a84d309e2188c00c8a13006a280419c4011913201ac44d80151142003444b801b003a0d9444e80110d660092008c00d112222643f7803300d6226c00a88a1112e006c00e8365113a0f1444f81430ff613c400881ff09d616a400f87510e9600a444e885710821dcc1ce85eb094614842a686b6805302d42b580450eee20d441b8204803f227400f80fa802301ac448889b113200343f78033112e005400d801d11420d9444e84f100222264448806b11360054450800d112e006c00e8365113a227c3f78033028613c442b884110a2007c3a9874b100214842588837073a127c2d486830a35004607d80b50ea21d2c0228835106e127c008401f90a224cc4208857113a0f143f787fb09e20f5c512817300a6191425887410e7a127c2f584cf0ee6257200ec8910fde00cc45081430ff613c402582b7113e1c94393872b0ec60b44014889c803701ac448889b11321fbc019801d002a22841b28897113a227c0a182a514f2006c3598024803701ac1b2889d113e0a940fd8a85055e050c00f889d113e0a9415781fb028601ac42b8211073a08c4117852100aa006a00fc0fb0ea6015c1378231045e0a0400f402591221fbc27887670649007e071805905f622aa00ec89111321fbc019801d112e005445081430396227a00ec89d00921ab4399891500be252200dc143001a13c403580e309b6016418880fb113e0a9417d803c802b226c448806b08e2212c00a88990fde00cc31e836500b50056425806b113611c444888990fde00cc02d88911132137400a84811531005606d889b00d609fc4b18223044e003444888990fde00cc4028a890536196c54e800f08e21d741f98873163a27a416f886b10ca30e442587fb15e6225c60787fd048607ec164830b0f92038c54287531432150c01280fb113e00ec307819f03322fec1738bbd0eb62b6c10a84970f7226045158391174a04b400e8c1714120b1c645838100360cbc0d4801f0d9e005464e838d053a26ec41d82fb12b205b41298ab105e62f445e9814f013e220c3d886a5009e115c2a4863280b722744188045016901660cc8838804f213c2bb840f004d015e44e864f08a61482023c0470c5a03e2029c83f0f8a17ac0da8168809f126c045404d89e2188c3fd84d310aa0e4c03980410622297408a89f707060ce2025c67312c901263f78033008d00ee5798897153a2244544803b0b3e05ea023c047113900f64ea87b2805300a401e40278136025c0448623004d011e39981ac808313c43fd8028807b03ec42b84e50d21008664588830a560082019c1c7112100be450896b0d5e0b8c1168161021d00962cf8a1900c21e342a182010066021c012401d8a760074017403b8b0e2a744488a890ffa167c328403984da29fa01ac8550d8e) (ReplayFast.packedGroup 4 0xc7418d839a800b00440018013113a001c17a889f11620d6c44d806b002e258c140827b06be00141b08c9d001a002c44c8019030e303c0a1821100121acc49c8709174a30e45fc8a9d15e60cd400d8763055a0a9455b85f510d2005441a8c8b0dee003c44c8ab710d21fec2828753051a008405e8324801f09ac0ff89870b522a2c14d854f001e10e400e81b100a200b456d816f0da2254c3ca86210045007654e83350536153c00784390ff623f43f38c8b156e21a464e801905ea1c2450c859f06e6188410a821f003e20d40c384050042126c3a5811d0f850056003800d0006227c00d82a5113601ac00b896311321d8c55b85f30ff609d4156800b0026227400c8143001224e43168505003a09ac4c380150362010c02882b300fe19842d880930c8a17640b58538802b226c035801712c62e940068a9d066a00440018013113a001c17a889f11620d6c140827b06be001444c801b003a09ac0ff85a915160a6c2a7800f0872322c1528361193a002c00c8c0f0e1230e45fc8a190b3e0dcc3108215043e005400f4021830e1fec2828405031e122c10d849b099e07942a0401f80422ef4552401d800e0034001889f00360a9444d806b002e22643b18ab70bea1fec009889d05ea22c4196800b00320d840a18211001224e431685050ea6)) (q (ReplayFast.packedGroup 2 0x3c0a18225113a08c41e48a0d00c605741ce400f8476003c18d80e0801f0034003800b00060014112889d113200641198244801307f43fd821904e22692002cac10026227400486b3113e001c17a800d0ff6226400585050006050c458821106c2006400287fb0a0a15c42938a5d0b9e16541834005800a) (ReplayFast.packedGroup 1 0x44a8001158200440018005045e08c45038225113a002c00680070a0a226c0cd806b0286065419387fb11321d7c44f80090792))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8900080400000008000a000000004000000084010000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8900080400000008000a000000004000000084010000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900080400000008000a000000004000000084010000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 76, 86, 91, 122, 157, 159, 175, 206, 215, 228, 231, 235] 0x8900080400000008000a000000004000000084010000810000000000000 hsat ?_ (by rfl)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j12.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
