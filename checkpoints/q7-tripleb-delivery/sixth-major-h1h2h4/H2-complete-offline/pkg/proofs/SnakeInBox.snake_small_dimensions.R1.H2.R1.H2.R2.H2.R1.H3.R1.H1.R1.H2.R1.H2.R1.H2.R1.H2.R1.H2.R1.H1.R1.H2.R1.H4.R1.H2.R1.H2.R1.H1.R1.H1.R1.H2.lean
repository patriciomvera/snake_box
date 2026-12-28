import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b21642a849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6589b)) (.fork (leaf 0xd219c32849) (leaf 0x110619268))) (.fork (.fork (leaf 0x107145) (leaf 0x2023f44087d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3346284d)) (.fork (leaf 0xd619431843) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x5d03a)) (.fork (leaf 0x10d18f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1da3a472865)) (.fork (leaf 0xf61dc39853) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc3d802fe)) (leaf 0x3a05c0b015229852028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1742d81d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23dc798d7)) (.fork (leaf 0x18628c41803) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x10e1dd)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb355f2bc)) (leaf 0x14227c4e899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ca1d432845) (leaf 0x1318b2))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xba16c0e81b)) (.fork (leaf 0x115195) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23a473869)) (.fork (leaf 0xf21d432855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd2d9e33a)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 5 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xf617c2d81b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x107131) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021fc3d877) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d21e434865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e635c698c3)) (.fork (leaf 0xea19431845) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x12222408809)) (.fork (leaf 0x13a2644a893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcb58f240)) (leaf 0x3b05e0ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b232462889)) (.fork (leaf 0xfe17c2781f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023f4768dd)) (.fork (leaf 0x15a2744688b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ce39471863)) (.fork (leaf 0x108a0f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xbc5712e0)) (leaf 0x1c62cc51883)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ce1a433827) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x20230440841)) (.fork (leaf 0x13e2744d88b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3945686d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x141852))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12581a)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 3 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e634c59873)) (.fork (leaf 0x104a07) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d21e434867) (leaf 0x13583a))) (.fork (.fork (leaf 0x101147) (leaf 0x14227c4e89b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b6354698c3)) (.fork (leaf 0x1c61ac33863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2402803004003004)) (.fork (leaf 0x16224446889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61ec39853) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc758730c)) (leaf 0x15a2ac5288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae324638c3)) (.fork (leaf 0xfa1742681d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x112a23)) (.fork (leaf 0x13623445883) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xda1ac3282d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x11b806)) (leaf 0x1822844f891)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1328b4))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7e0dc17827)) (.fork (leaf 0x13225c4a889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d239464869)) (.fork (leaf 0x108175) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x103153) (leaf 0xd65a5348)) (leaf 0x16a2cc52835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc21742d84d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x20220438861) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3746d89d)) (.fork (leaf 0xda1ac3182b) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1d239c728e3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ca1d434865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x10813d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1d439865) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcf597242)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x10d1cb)) (.fork (leaf 0x1021842e859) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x85)) (.fork (leaf 0x10e18d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d2394718a5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x125e44486))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xc05792f0)) (leaf 0x1ca2d4548a5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c23646b899)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca15424845) (leaf 0x20238440861)) (.fork (leaf 0x1762744d81b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1181ef)) (.fork (leaf 0x1021e43a869) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdcdb2362)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5689d)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc71873)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be36c4d85b)) (.fork (leaf 0xe21a433829) (leaf 0x11161b268))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3345688d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe619431823) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7506a)) (.fork (leaf 0x12223c46889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea39462865)) (.fork (leaf 0x1e61dc39853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x11f88e)) (leaf 0x1622b4558a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ca354668c5)) (.fork (leaf 0xc21742681d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15226444809) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21b435865) (leaf 0x138840))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb5563234)) (leaf 0x14227c4e821)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x106605262))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x14227c1081f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1e23a4728c9)) (.fork (leaf 0xea1942a835) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xd4da2246)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x118a2f)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2022043f861) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e636c69893)) (.fork (leaf 0xea1b434865) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2744a893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c63867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc214427811) (leaf 0xcd593242)) (leaf 0x2f0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10aa13) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19a2b44888d) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021c434831) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11d80a)) (leaf 0x1ca2b4528a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ce19c31847) (leaf 0x10c611266))) (.fork (.fork (leaf 0xca13422843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1b62744d893) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x10d1ef)) (.fork (leaf 0x1021e43b875) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdbdb035e)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1b61742d81b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021f43d83d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21a432829) (leaf 0x11462126a))) (.fork (.fork (leaf 0x10c147) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635c698c3)) (.fork (leaf 0xe61ac31823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11620c05803)) (.fork (leaf 0x16625449883) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61cc31833) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x120890)) (leaf 0x1da2b45582d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce35c63847)) (.fork (leaf 0xc217c2781f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1962ac45883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xda1ac2682d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb956b236)) (leaf 0x1422744c821)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xee1a433847) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1622b41882d)) (.fork (leaf 0x1b22644a889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1dc39837) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd85a9248)) (leaf 0x1ea2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c632c61883)) (.fork (leaf 0xba16c2a81d) (leaf 0x129822))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14622c41803) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61ac2582b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb155b2b4)) (leaf 0x3785f0a013e2684b01e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1b432845) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xea1541a815)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23a4738e5)) (.fork (leaf 0xea1cc32835) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd159b244)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3346584d)) (.fork (leaf 0xd619c32863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x4f01e)) (.fork (leaf 0x13e23c4580f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ca38c628a5)) (.fork (leaf 0xea1cc31853) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11e88c)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c4c859)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xee1cc33863)) (.fork (leaf 0x1b627c4d88b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1021e42c839) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b21e42c855) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be36c6589b)) (.fork (leaf 0x1d21a433865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1422744d895) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3746684d)) (.fork (leaf 0x1c61ac32863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x72064)) (.fork (leaf 0x11318f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3b472865)) (.fork (leaf 0xee1cc31853) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc4d82302)) (leaf 0x1762b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ca334648c5)) (.fork (leaf 0xc21742a84d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15224444809) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb4561234)) (leaf 0x1822844f89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ae2644b893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1d432835) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x123896)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1161bf)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d21a432829) (leaf 0x13683c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1be2844f81f) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e635c69853)) (.fork (leaf 0x1ca19431845) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x15222414809)) (.fork (leaf 0x1aa2644a893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3a473867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x121812)) (leaf 0x3b0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b234464889)) (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0x12c828))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19a2b44688b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021c436851) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xbd5732e4)) (leaf 0x15a2a4528a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee19c31827) (leaf 0x133836))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xda19426845)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3345686d)) (.fork (leaf 0x2ec1f83c0770e41982b036) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdb5af24a)) (leaf 0x17e2f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 27] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b61742d853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021f43d875) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d21a433829) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x107147) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b635469893)) (.fork (leaf 0xe619c31823) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1a22c448889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xe618c29833) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc8589310)) (leaf 0x1da2b45588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x10815d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15623c45883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x116a2b)) (.fork (leaf 0xfa1b43584d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb8569236)) (leaf 0x14227c48821)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xd219c31847) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc611421803) (leaf 0x620bc1682b)) (.fork (leaf 0x1b22644b889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23b4728cd)) (.fork (leaf 0xf21dc39837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215429845) (leaf 0x124898)) (leaf 0x16a2cc4a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19631c61883)) (.fork (leaf 0xba16c2a84d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1f23d4728b5)) (.fork (leaf 0x20220430841) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf61b43582b) (leaf 0x118629450))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235462895)) (.fork (leaf 0x1ca1a432845) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xba1540e815)) (.fork (leaf 0x1aa2744a815) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1d439835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe214426849) (leaf 0x122894)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1a23346584d)) (.fork (leaf 0x10218428821) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x87)) (.fork (leaf 0x11218d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da39471865)) (.fork (leaf 0xf61d439833) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc157b2f4)) (leaf 0x1ca2b452825)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c64859)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10de14426))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xda1ac32863)) (.fork (leaf 0x1b627c4d893) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021e434859) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x104159) (leaf 0x12781e))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e638c69873)) (.fork (leaf 0x102a03) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21a433849) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ba3544e895)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xd619c31843) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2102202402803004)) (.fork (leaf 0x16224447889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ca31452865)) (.fork (leaf 0x1e61ec39863) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc6d8623e)) (leaf 0x1da2c4568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1ba1742a84d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1922a444809) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be36c6b85f)) (.fork (leaf 0xfa1b435865) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb6565234)) (leaf 0x1c22844f899)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x15a29416825)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e23a472869)) (.fork (leaf 0x1ea1d432835) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0xd5da4246)) (leaf 0x10d1b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 6 4 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(inc h 10 6 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2023045f8b1)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2022043e861) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x107169) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xda1a432825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2744c895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21d439855) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe214427811) (leaf 0xce595242)) (leaf 0x1e22c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b63346588b)) (.fork (leaf 0x1021842f851) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023e478881)) (.fork (leaf 0x15a2744680d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da3a4728e3)) (.fork (leaf 0xf61dc3a873) (leaf 0x125643484))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xbf57723a)) (leaf 0x16a2b4548a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ce1dc33847) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1b62744d88b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x114a27)) (.fork (leaf 0x1021e43b859) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdc5b1360)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xbe16c2981b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021f42e83d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21a432849) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2844f897) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c69893)) (.fork (leaf 0xd219431825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x14620c11803)) (.fork (leaf 0x1a625c49883) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239c718c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xca58d240)) (leaf 0x1da2f4588ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a232463889)) (.fork (leaf 0xbe16c2781f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x110a1f)) (.fork (leaf 0x15a2444688b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ce394718c3)) (.fork (leaf 0xda1942682d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xba56d236)) (leaf 0x16629451883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xd219c23827) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xea1cc1a833)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1da394668ad)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd95ab248)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 2 7 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca324628c3)) (.fork (leaf 0xba16c2681d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746689d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1378be))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb255d2b8)) (leaf 0x2f85009f1342584701e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba35462895)) (.fork (leaf 0x1ca1b432845) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x13e25c0f817)) (.fork (leaf 0x10f195) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1d239c728a9)) (.fork (leaf 0xea1cc2a835) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd1d9c336)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0xce19431843) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x5702e)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ca38c52865)) (.fork (leaf 0x1e61d439853) (leaf 0x128649276))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc357f23c)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3746d89b)) (.fork (leaf 0xe21a433865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x102145) (leaf 0x2023c440871)) (.fork (leaf 0x1b627c4d81b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xf21642a819) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba36c6585b)) (.fork (leaf 0xd219c32829) (leaf 0x110619430))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19a3144684d)) (.fork (leaf 0xd619431823) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x6a054)) (.fork (leaf 0x11018f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ea3a472865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc4581300)) (leaf 0x1762b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ba1742d81d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13224444809) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11a804)) (leaf 0x14227c4e891)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ca19422825) (leaf 0x105603262))) (.fork (.fork (leaf 0x10ca17) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13e2644b893) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23a473869)) (.fork (leaf 0xf21d42a835) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x123816)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1141bf)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x128820))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d21a432849) (leaf 0x115623444))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2844f81f) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e635c69893)) (.fork (leaf 0xca18c22825) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1322240c809)) (.fork (leaf 0x16a2644a893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de3a473867)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcbd9031e)) (leaf 0x3b05e0b015a2a84602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d232462889)) (.fork (leaf 0x1be17c2781f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2744688b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021c436869) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xbcd722e2)) (leaf 0x388590aa14c29051822)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xee19c31847) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xba15426845)) (.fork (leaf 0x17627c4e89b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12589a)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 3 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xf61742d853) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x10817b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d21a433849) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x104147) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe619c31843) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x640a813024043084)) (.fork (leaf 0x16228448889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1e61ec39833) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc7d8830e)) (leaf 0x15a2ac5282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19623445883) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1da1b435865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xb7d68236)) (leaf 0x1c22844f891)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1b235c69897)) (.fork (leaf 0xee1a433863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa611421803) (leaf 0xee19c1b827)) (.fork (leaf 0x1422644b889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d239454869)) (.fork (leaf 0xf21dc39867) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x108153) (leaf 0x124818)) (leaf 0x1ea2d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x19631461883)) (.fork (leaf 0xc21742d81d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23d4728d5)) (.fork (leaf 0x20220438841) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf61b43584b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xd219422825) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x10a13d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1aa2d44e895) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1d439855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x122814)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x10f1cb)) (.fork (leaf 0x1021842c851) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7)) (.fork (leaf 0x10f18d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da394718c5)) (.fork (leaf 0xf61d439853) (leaf 0x126645274))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xc0d7a2f2)) (leaf 0x1ca2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1c23646b859)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd219c32863)) (.fork (leaf 0x17627c4d893) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021e43a859) (leaf 0x142854))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdd5b324a)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x10117b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b634c6585b)) (.fork (leaf 0x1d21c434867) (leaf 0x11161b434))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ba2744681d) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae354698c3)) (.fork (leaf 0xe61ac33863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x79072)) (.fork (leaf 0x14224447889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea39452865)) (.fork (leaf 0xf61cc31853) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xc658523e)) (leaf 0x1622b45588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca35462845)) (.fork (leaf 0xba1542681d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x19226444809) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21b43584d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xb5d64234)) (leaf 0x1822844f899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x390360680ca18822024) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x7a0d416825)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ea1d432855) (leaf 0x140850))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xd55a3246)) (leaf 0x3643c85b0b416628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 6 3 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 10 5 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2023045f8b9)) (.fork (leaf 0x1b616c2981b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea3cc72875)) (.fork (leaf 0x2022043e879) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x104169) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xda1a432845) (leaf 0x1308b0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee39c71867)) (.fork (leaf 0xf21d439865) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xcdd94242)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021842f859) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x125643274))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x11d88a)) (leaf 0x1ca2d4528a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ce19c31827) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762744d88b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1101ef)) (.fork (leaf 0x1021e43b869) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdc5b124a)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf617c2d853) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021f43a83d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d21c434865) (leaf 0x114621440))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2ec568ab)) (.fork (leaf 0x14227c4d897) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xd219431845) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x12620c09803)) (.fork (leaf 0x16625c49883) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61cc29833) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc9d8c240)) (leaf 0x17a2c4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x19231c62889)) (.fork (leaf 0xfe17c2d84f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x10ea1b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1da1b43584d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb9d6c236)) (leaf 0x14227448821)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ce1dc34867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x720dc1a833)) (.fork (leaf 0x1b22844c889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xee1cc33837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd8daa248)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 11 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1742d84d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18622c41803) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13783e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb1d5c2b6)) (leaf 0x3785009f1342584701e)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b23544a855)) (.fork (leaf 0xda19422825) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x10e195) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ea1d439865) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd1d9c244)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da3346584d)) (.fork (leaf 0xe619c32863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x5602c)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ca38c62865)) (.fork (leaf 0x1e61d439863) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc2d7e23c)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b23544c859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x134838))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xf61cc35863)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdedb624c)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b21642a819) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xf61cc3585b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be36c6585b)) (.fork (leaf 0xe21a433849) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2844e88d) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3344684d)) (.fork (leaf 0xe619431843) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x73066)) (.fork (leaf 0x11518f) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da39462865)) (.fork (leaf 0x1e61dc39863) (leaf 0x13c848))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11f80e)) (leaf 0x1762b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ca354648c5)) (.fork (leaf 0xc21742a81d) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19224444809) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb4d62234)) (leaf 0x1c22844f89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1422741081d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1d42a835) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd45a1246)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(filled h 50 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1171bf)) (.fork (leaf 0xf616c2981b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ca19431825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x19222424809)) (.fork (leaf 0x16a2744a893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c638a7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x121892)) (leaf 0x3b05e0b015a2a85202c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d236464889)) (.fork (leaf 0x10915f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023fc778bf)) (.fork (leaf 0x15a2744888d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e639471863)) (.fork (leaf 0x1021c434851) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xda17426845) (leaf 0xbdd742e6)) (leaf 0x16a2b4528a3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1338b6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xea1942a845)) (.fork (leaf 0x1762744d893) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x108177) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdbdb024a)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021f43d86d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21a432849) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x109147) (leaf 0x1da394568a5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b635469853)) (.fork (leaf 0xe61ac31843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x12e25449883) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1e61cc31853) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x120810)) (leaf 0x15a2ac4682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae31c61847)) (.fork (leaf 0xc217c2d84f) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19623c45883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023846e8d9)) (.fork (leaf 0xfa1b43582d) (leaf 0x139842))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb8d6a236)) (leaf 0x1c22844f821)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ce1a433863) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xda1ac1682b)) (.fork (leaf 0x1422644a889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e23b4728ad)) (.fork (leaf 0xf21dc33837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215429815) (leaf 0xd7da8248)) (leaf 0x1ea2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1742d855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x12622c41803) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61ac3182b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235462855)) (.fork (leaf 0x1ca1a432825) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x13a2540e815)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23a4738e5)) (.fork (leaf 0xea1cc32855) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd0d9a244)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19a32c6288d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x4e01c)) (.fork (leaf 0x13e2444788b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea39471865)) (.fork (leaf 0x1e61ec3a873) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11e80c)) (leaf 0x1ce2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646b859)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xea1cc32863)) (.fork (leaf 0x17627c4d88b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x2023c4768b1)) (.fork (leaf 0x1021e434839) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12681c)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 0 2 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x108159) (leaf 0x12789e))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e638c59873)) (.fork (leaf 0x10317b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21a433829) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1be35c4f897)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ae35469893)) (.fork (leaf 0xd619c31823) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x610a212422843084)) (.fork (leaf 0x14224446889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61cc29833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc758723e)) (leaf 0x17a2b4558a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x10f1c5)) (.fork (leaf 0xfa1742a81d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee39c6b877)) (.fork (leaf 0x11e23445883) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xda1ac3284d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb6d66234)) (leaf 0x14227c4c821)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xea1941a825)) (.fork (leaf 0x110197) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23a472869)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x101153) (leaf 0xd5da4346)) (leaf 0x1161b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2023045f8a1)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2022043c861) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61b435863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x17e27c4781f) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba3646a895)) (.fork (leaf 0xea1a432845) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1aa2744c895) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21d439835) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xced96242)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x1021842f821) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x5)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d2394718c5)) (.fork (leaf 0xee1d439863) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xbfd782ee)) (leaf 0x1ca2b4548a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ce19c23827) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1161ef)) (.fork (leaf 0x1021e43b839) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdcdb224a)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1b617c2d853) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21a432829) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17e2844f88f) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635c69853)) (.fork (leaf 0x1ca1a432863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x18620c21803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcad8e240)) (leaf 0x3b05e0b015a2904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b232463889)) (.fork (leaf 0xfe17c2d81f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023f47a8dd)) (.fork (leaf 0x19a2444688b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ce394718a3)) (.fork (leaf 0x1da1b42682d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xbbd702de)) (leaf 0x16629c51883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ce1a433847) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xee1cc1b833)) (.fork (leaf 0x13e2744d893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1da3946686d)) (.fork (leaf 0xfe1dc33837) (leaf 0x13be704de))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd9dac248)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ba1742d84d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f23dc798e7)) (.fork (leaf 0x18624c41803) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb2d5e2ba)) (leaf 0x3785f0a013e2684b08e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba35462855)) (.fork (leaf 0x1ca1b432825) (leaf 0x131832))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x4207c0e81b)) (.fork (leaf 0x111195) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239c72869)) (.fork (leaf 0x1ea1d439835) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd259d338)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3346288d)) (.fork (leaf 0xe61ac32863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x5b036)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1e61d439833) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc357f2fc)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21a433865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x103145) (leaf 0x2023e440879)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc718d3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdf5b736c)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x173e53f85db013e09aa2dfc12b025a0cb22d7c88b111e0caa2cbca7f04ea2b4c1384595887a29da2c2c09f14fd15ee1df83bb065115e61e183c1065115d622e84630ae3222448b456f87360e8419645699e4e3cda210c4211ac5159e2108d608acb10846af4563884235722afc4211ab50ebe1d78c708a670ebc6374531875e31b2297c3af18d514ae1d78c68879f0f3c6314527879e3182289c3cf18bd14461e78c5c8a170f3c62d43df87be3112284c3df188513be1ef8c4089cb0f7c61f44e387be30f226bc00b186913561f48bdc89a70fa45ed44b987d22f62255c3e917ad12461638bba87c70f8c5d5447787c62ea21f2c3e5173910361f28b9a879b2e3420683cd16fd11d62068b7a88e729c4426447194ea1b32237ca710d7111b653886b688d729c4337430f94e60c3a051ca730145117e19a85448893048453c442b9af221646bd44219aae00046ac441983f229f20ccca73032e0662204c08700fd0f9e1bb806306fd0f865d98bb5012f1ad404b8a8287bf30e41aa8c3a879f315c62c819794fa065c53f43c9988e2b3462443af98ca0d8c63343ab8de22a02164cc2518462fdc5638bf8820b30340828c0e8017002c60f8c0d181e0e1c00583d307d2307c1648bcd17ba2fbc00583e9058e307c1648c21180a301c5fb8bf917d62f6c20c8bca870f2f845628be28593303c6068bc3157a2f12005c42105920fa45ef83d317a20f9c5e083e317620ebc1d583c9079e0f7c1c3800b1e6a3ccc5a0400b80162d3a1c3c38716b90f7e1ef8b66879f0f3c5ba43c987922e121d5c3ab17290ebe1f08ba285930fa41e982c707c60f945f98bf517c22f8c5ee8bcd179e2f0c5e28bbd17562e7420483cd075e2df45bf8b7916da0b245b54409971a2e1c5c4810b081110861f483d3058e30246058bf717f210545f78bdd179e10665dd8bb3156e2ed220acbf917ee2f845618be2881b10345b4835116d510361d78b6c88131c9c53c43e997a60d845ea43d3858e0f9c5df42c787d210241e983cd075e2e3c5c88b8916fa2dfc5bc8b6d058e2daa204c3e5173d0fa61f18bac87cf0f9c1f283e117410f9e1f18bae87cb2e5c0018b9887c72e941a98ba687c30eac1e98b9287570f241d58b8287930f3c1e48b72879f0f7c1e78b6487bf0f7c1f08f331e622cfa1f0c00b16990f7e1c38b5a87a70eac1e68b8087570f241d58b7087930f3c1e48b62879f0f3c1e98f311e5e2cf21e9c00b16950f3e1c38b58879b0eac1d78b6e87570f241d58b6087930f241e68f2f1e5a2cea1e6c00b16910f261c38b56875f0eac5af83af07923cac7948b368793002c5a243af870e2d4a1d5c3ab075e3cb47958b38875f002c5a343ab96aa0e1e5398b50801729bc5a1400980122c0c005437380122c04005437180122bfc005436b80122bf4005436780122bc4005400780122b840054005800a2a9c0034363800a2a940034361800a2a8c0034003800a2a84003400180022a7c001435580022a74001435380022a6c001435180022a64001432f94ea29c4549432d94e629bc548432b94e229d4547432994de29cc546432794ce002a192ca6100150c8e4fb800a8643219c003431f90ca001a18ec861000d0c6e42f800686332174003431790b6001a188c83900050c0e41b8002860320d400142ff9066000a17ec82f00150bee416800a85eb1dfc00342e38ef2001a16fc75f00050b763ae800285b71b6400342d98daa001a16bc69900050b5634a800685a71a4c00342d18d22001a166c68f000d0b2e34680068593194400142c78c9e000a162c0070c960012161c0070c92001215bc0070c8e0012156c0070c860012146c0030c820002145c0030c7e0002143c0030c7a0002142c0030c760002133c0030c72000212fc0030c6e0002125c0090c6a002a122c0090c56002a121c621001108fe30e80088473186400442338c2a00220fbc5f9001107ce2fb800883bb17d400441d78be200220eac5ef001107362f68008835f17ac00441ad8bd200220d5c567001106a62b28008834f158c00441a588ea00220d1c473001106862388008833f11b4004419d88d600220c2c32d0009060e195800483030ca4002417f864e00120bec325000905ee191800482ef0c84002416b863e00120b2c31d0009058618d800482bb0b7c000415b85ba00020acc2db0001055e16c800082ab0b5c000415385aa00020a8c2d30001053e1688000829b0b2c00441498592002209bc2c70011046e1628008821306bc00240e9835a001206ec1ab000903660d4800481a7069c00240cf834a001205cc1a3000902de0d08004816b067c00240b3833a0012058c157000102be0a98000815b054400040ab81720012054c0b70009029e05a8004812b02cc002407d8162001203dc0af000901e6056800480ef02ac002407581520012039c0a7000901be03e800080db01e4000406b80e60002034c06f0009019e036800480cb01ac002406380d20012030c0670009017e032800480bb018c002404980c20012017c05f000900b602e8004805700bc000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1892091c12314f11f76033832c8fb72a242a18aeb0a811dfe3bf8b8a897312e460b45bb8b763bea3ecc5bb1df11f5e25c8c1887c30f845db475d8eba2f1a378c27b04f20cb417786f106fd1f4e12a8acf04b11f3e6e583a31b991f3670e88ed1c3d1f2e160894d0f8b1cc408f47c3813e1ee64a58a788f6724bc34b891310da0caa3d8c37702f60de23d1c34b068a244a3cec00506591e6669e82c11a751e566858ce719dd1e4e53b80f7157e03d23c7c92b124a0cd41bb478d90061fca3c4c34b12211e1e0ca84f68f030dfc555837a815b02bc05684188e370bcc1f64705878a16a232dca7f04e609ac27b80770db517ae544848f09ad08061008a7c8a7728b45188a8305e6131a26bc54315d214ea269c2f30b92131a248c8e911ca2a5a20ac5eb15150fa653b80ff155603ea1efc2f30b6e131a1e9ca17111a2a0a1e7ca7f04ee09ca1e4c1b50a8d0b0654083c9058229f21e4c81f14f10ec60bc86c0875f10044768a82858f11fc2a784c6820b0d4432d4103912a224419540d59b960ec46e6400b87921e041d783cf07c631541ef84d30922002c16383d307d230d46118c3717c210540818be317c230946118bb3176a03543828a7682072eec5e7810517c62f846128c2317862f14081871b14f104165ee8bcb17b62fc46028105183512462488beb09ae0b2460044d389ae0b242698c05183a002c61b4781837a31fa1e4cc9319221e0464083c919051e061f18c510a4e14cc284c1bd18f90f8e2848781097230741f184d3180d1e0661984b9182e30346078c31184a2b2461144b987c6300c600841507cb0f345f343e3879a12445f643cd89721e043c383e307ca1dfc1e6478787c22ee23c0c75d17911dfe53e8b8900b62e1a3becd49000e352a3bdcd87000a36223bccd950696365a31bce59129a395a2a9cecd0aa63b3a2ddc6371dee16ec77a46378c6e2a2a3bacf1706e63c6226acf1f00123c82269c49117e213543ae83d317991246269877507c212423bac75d17950f865d983e114ee024c5da41bd98e606f46398a810f0e31d20deca7b18ea06f4544442b9af635e4215830d150d1dc613d82550ec3023c0458a83125229da135c26b14fd1d7e23c8616853b33ec14e8cfc8ebb2f0c0508bc483fb308c612875b0eb20cba0fcc6610e1d02d653e81f9016a07f23abc36106591d4e0a0832c8d1724d44998a96887f29dc21f84350d1617ba28dcead0a363aba370c6e10cc2196a3a8c71d0bdd1d360cb80a104d51d2e5458a131656286213ac27514fd1d1e039807704a51d16055809504a5117e22f8a888b47168c545473f8ade0cb402783908e7b1e8c53d47378f0e2a0239ac743065d1bc613b827904fa0cb41d986f115291cb6111822506511c9e1bf83e7099e131c0c187268e53289c4ad8a1a8e4f03641964725901a0a9c53d471982ca0cb238bc54b0aaa2a5238ac71514ed1c4e55c82568e1b09e40b782588e1703ec0808809008229ea383c5c304fa0952378c54b076a0dfa374c22500fd1b7e13c822302c6096236ec5510902131a36dc5010a060cb236cc499092e0ca236bc393072e2ac44a98a7886970d2c54446d59506232c59088cc8da715bc1bc46d1918e2a0a190c8e306422362366c27904e502de1358271016e1b2e13d832c8d8b0aac3f946c39d5a26fc75746c184a62acc12b45538aa62a2235ec34b0a811ae62a18a888d6f121429e42f9950610142e082f907d51ad66f988b11be91a963da87b1152d1a8e3d987b9152d1a8653e83910bea0e340fc8165016a0cb2311c8a90c451a7654087830f8e1fca34dca49150e185453f469990d60caa34bc8a710d6244a31bcef51dee18dc5178a828d2b20243f9469391f223d419746918b920fb2347cad103fd1a363188a128d171abc5414689995e3312343ccfb04fe33f2342ca4911422154341c8e3161e2372092c12514f11a064678a828cff148454a467d8f0619ee3b487628cf32a2429d8af50a7d19ce29d8a888ce32a1c52485f3136519be76f836b1dc10c8616c83208cbf3ab475789c5138e0cba32cca790caf0aec0934655824e29e2329c94b0bf1048653c8abb0241028605086cb14f119466f78e048c9f39941b38e668c873c04321464d8bd22372325c48b0b39192657685a48c8f11fc2cf43158ac20c52322ca810dde1fda1b8c3711e15190e1b88f088c8326e44db8a968c7f29dc40486e30e210b8e53d87a305c61e8231ec6df0d3d066e2b0819a8c771bbc48b46399d5a141475746379dea172c77b43719e0a0dc478346358f921f1c1954631914618c2317c62f14ed18ce53b88090dc61c3a052c6e90e1d006600c80a48c632284195462f8e1e2c44386430f861e18b642c8a868c57132c57384cc8c53238459788da86430c841974625832a080a30dca771012186a311c8a7065517ee1b885fa8143028453f46218b422a2a30ec371080a17ea30dca77125e1bbc387461988f2150219bc33706620ca230bc4c7099e0364280832c8c2b29f40ca84188ba30cfc2e8431b91b20c6c46f4613832a13c2306ca2d1429182e53f818904e917fe42a88d88bf3238459188de8bef292444688d88beb07f453e45f392d225ac19545f194922a2a2f7c71314ed17b624585eb8bb616722eec5dd14fd17a647385e8878b0f141e383288bd323ac19745d38e2e29da2e8c3390651) (ReplayFast.packedGroup 6 0x278c51d8a628c2320a441345bb94a21afa2b0ca5d0d9d11a652d86ba88cf11a4233452d8ac214b2110c5610441071e2b081c68627184418943cd879a22d2206c3cd182610343ba8c2a89c70f34271866f1829154e2a985ba911f223c2dd48958aa62252485c88f1129241e7558ebc920b3aa475e49039d563aea480cea91d7523fe7408e9691f73a0474a48f59c86159a478ce1b1c6123be70c8e3091cf386c71748e19c3238ba46bcdef1c0d23566f88e0691a7371c6ee48cf9b923772466cdc91bbd232e2988db28843348421048c99a461082438cd2310e1231e67b8d0c918b33e468748bf999a3382005c00b197922f60058cba916b304c27143cd916a0f345f448b597ca2ffa26acf0f09a914ce78684d48a4f3c3c78945099e1a3c4a1c3c387194911d61c38ca280170e1c0058ca687c711d46454387916a14242998527070e0f8c62948b588ea323a457c4751919135678884d486e33c0c1b845bb9de616ea44acef10b751f6677787d891233bb43ec45539d96154a447cec90aa51dfe763877e8ebb3b143bf464f9d821d722b3ce550acd159672985648c6f394432786371cbd193e3278e6c910f382c442cdf71103379443acdcf10e736e43bdc42b1b4914c66ba85308a5f35cc29745139ade144a3bccd6b0a2110ae2af87790ef635a42158d7c8ef71dec6c547798ef23662210cd37084121c669c842089cb34d427247999a661392255cd2f09551df669584768abf21bc2af877d1a521e6469f477d8efa3532437cd1310d333fc433cce910cb334c431ccc310c332b4295cc990a1706f464244e3985210320dec775037a14ac2858c4b184e138a0dec1bd18ed1dd6608866f97ca2fea1f0cb7907c115a65bb83e089ab15a426a87751e39135626a8f248ad315a433787751e3519be26a8f228aa719bc76e85531da919be3378ee68eff1dfc76d85531da51dfe3378ee48ebb1d7476c85531da11d763378ee28acf159c31b8e628acf193c73845658aca18dc73045658c9e39ba2b1c5630c6e39722b1c64f1cd514c62988563085636122b1c77b1b2514c63bc8da08a5f14bc298842b1b0514c63bd8d908a5f1de46cf45138a2614bc2158d808a5f1dec6c745138ef23672288c5110a2610ac6bf45138ef63632288c7791b35108621085110f32351a288c77d1aa913962b384e50f323512272c77d1aa512ae2b284ab0f32350a255c77d1aa111de2b184770f32350223bc77d1a9d11d623a8531070e313c2894475837a31ea206c40d0a5e14442728c4c881b06f463c43e189561d741f08477081a11d43bf466d8cda010c53b47199c92391c38c8e47089a392238cc92b1505118e4a9846314f10b86000837f07ce1c6417043d38b7217342e483d2816f02dc53f46e986a6027c374415f86aa06fc0c7815e80ff0d4c042807e8e270d4c05e809f00fd14ee514853a8e1b09e40b787130e191b861a886e08cf70d5433d485f86a61ba2394c72915151b3653f81890d9918f61a9863c904329245438a4b0c2629fa388c2c11041189e5458a2912c628522f6c5ed1515135e26b8a888c3f002422d86050c4d049e53c80650092049a2d2ca770e222c342e941e788760dcc2aa86010c3d06c61b18503031608140b881b083cb29ec0f28acb03cd168654585a515de1682090c12102491fd63fa8a8081770d8405d459d8b3a2a2a2d3c5a7151513c62788a868f531ea453d43ed87da2a0a41dc001107521764d88a8690b726cc5434859800a21a242bc9af150d21361b9861e81f703ec53b470f8e1e29da425c71114ed1fde3fb8a808fe71fcc5404845919a2a0a421c8c9150511c6050847081470284051483d80020b8241cc8cb15050d9e1b38958906f0d540af43eb87d62a0a1f7c3ef15050fc61f88a8287eb0fd454143f387e62a0a41ac35300fd03d607a8a7681ff03fc53b40f781ee29da07cc0f914ed03f607e8a7690670d4401841ff83fe29f2279c4f3150d20c627c8a8689ef13dc54344f589ea2a1a417c363036115ae1b5856a83f707ec53e4071800601c20f0c1e114f520b60f38a7a83d307a453d453d8a7a2a223b1c541151114fe29f8a88859f0d543b1426f84de29fa138c27114fd09b61368a7e800f001c167427384e629fa2a2c54515111e963d28a7a8f3f1e7c53d47a78f4e29ea3d0c7a114f520ae1b98a62904b2864545482394262a2a3fcc7f915011fc650d8a8a8faf285c545473b942a2a2a08fc11f14f1047608e8a788b3f167c54547398e7229e234fc3530d3d1cce3998a788a1b1cec53c45078fea2a02277c7f1150112e6004862687cb141c2868a94870f13bc1c38c2d185e309461182c909720e1c61682c9184630946178749181e304c5fe83e517c20eac5f144b994ee04cc53c8c0d18262ff41f28be10dfa2f8a1c3c7d70972303c60683870972303441287d710460f945ff8be509561d741f08477081a1dfc23a8b77155a2de2412c4b9181a1f5c53b8bf917fa208c1f2438797ee2ff41c383e490472f840618be2903f349c3928d24902738743498e1e90232a04404869c83c7078c53d480f86860d24194480786160c242fb8a869003032c06483288ffb29dc40286b30bdd1fee53d873d05c61f963db85e88fc729f40df818f083118fe53b866b0c7d1e264888b25122d150e54485430a822bac3c447e189060ca2312c06900ba))) (q (q (ReplayFast.packedGroup 6 0x46e0a4811b0be91a065418681108523d62b48a10911f3b5c44747198e3223d22b1ca390e32158a327ced70c9d18de38c8636915f15a4457477993921de2215c56913920f842158dc08a272724289452f939214ba465c9c9119511d62b4847487c715a41f141bd87c215a40de43878ad20e1a2afc3e1139215a42af8e0c88ef15a44e483e108ed19f62b483e10cf91aee1f089c90ad21aea288c3e10ad227242888de68eeb0f842b487748a5715a41f0852a8a1715a41f0850a89c715a41f084e2859315a41f082c8917f002c45f490b9dae242a2a9ced70aa5225676b88948eff3b5c3bf475d9dae1d7247fca3911fd23ee51c88fa8acb1c642b245678e3239142b34a73947239f2375ca391cfd1b9e37386eb0655064e0c9883694e329dc21e80fa94df2a1c536c19504e529ae3438d0894d301541944a6783221062532ca7b0f522c5c39e4a6394f6010415181e094c32a240e0867294bf33ec14d8cfc94bb0e8401e837c94b72a0c04885c907d5296661287491845214619788510641295e53d866114ab20543d04a5387c215a464b852a94a30de4526c39d073e2a52525c27b04f21cfc523c56f060e0e5a33bc86d0cbb249448940f994ee03e455980fc820b19dc32e8104948b2a242ac81b50ec5290e045827b04b1178e4d985e293d717244f54a419502141c3fc86f70c6928fe3e78dd8946728e438c8e851b6e36b46df8ddb1bda380470a8e2b1c7e159473f8e91137e3a3473e86371c76389c7088dfd1bd61f3c6ea49bf9dae3a9c50a8907112a1d7445ec3711122190c5194515937e145454346f99012024453b400b8ad222f451f8c9514761be40054a3f88ea002a51dc20d190128e65448e73090a39d22b4cc4702f231221f0ca3907c219b42b44a3994f615a402283e0946b113453b4a339e2a135237cc3e3070d012e02580331065113e223844f15291bd6612813318450c7e37a86f906550c7602a8034862f0c7418b88e286330c7c18c88e2806b00d44194a318ece1e82340cb0d0d0128be175893b861220f2226c44d12762a0a515c0391065288e0c284070659287e2d585a894330e9c1964a178bb616a2040c09b010115262a48a94942b3adc75c86391d323a824f5c09113d5284e654821b1955103665a83cd992e1b3a164c3cd05921032508cc9708ea29f465b8cb9041a327c64083e2828f08540a38006941b3754503cdab1b7d1ebe65487af1955274e75689d31d5d03ee07d805f01ed0836654820d1955280e2f486830bf2214c363832e940329ec3b687af0f4d27de47586c711bd27d67468ea093e7028403f49ef81160a443e949ed928e2a5a4f5c17504a127962dc85a893c704b453c49df82ea133216dc68105b61b424ecc30b11b127561a383410651274604e80ba939f01340fd49b39492178454347df89fe26ca16cc8e305b223623b2ccfb0fbe33f20a5c765059d05166128c23028a052c19649cd843215aa4e5ce151c55020604088349393359417b8d669293015c4a4430b861620f2168c7a105a21e9a4ddce911d4a3ada4dac3af065926ce27e8a94936326c454348d199b233ba355c6ab0d3d1ac635888d0936313f427b49af94f21d043638738935716f42cf49a98aa20f224d3c6c90d3d269653b86b3102a1c3a2caca770e821ab42f7443f8b2a10f43a0843e9347031406383289343248c4988640933f15640208376933309bc568827092ab16dc4aa4751836a19ca31eca770d521d4431e499789de2c6c3fb499394f615640ba89930376078a4c9ca7b0ab205d4174899303c5265639287f6932706e419449918f0a1e0c195498f8cca04124c0c37915ca0df233dc7830cf525fe4ae895f065525e6420883a92e7153c2a245cb8b9616dc3eb497180c2019407e496f86521cb40af496d937626f41974967836a29ec39b8694812f025c53b496185821fda4acca7b041200fc0f2468f94fa1a3c2fa49578b7a25562e5873a92a70cec063890e8fc312043f04951856a0af454a494f82ea157417984d315e613123ffc81b0ffe1fd24a6c2e71079252601a80c7036620ca4a1ca830b7a02241f6422f846208bc194492b807224aa4a0c2eb107924fe16084ee927b1254249832883c329ec2ae817503c22b540f14935840a0824196493381220fb2495c2f30aba0dda27cc4f9150d20b653d803f041220b2487c037121b070441948b58de61a7a1a6c34d069e0ca2443c96312ca0caa442c92b089a2a0a440ca83124a1b4243ac54f151211e422f48738a9e0cd43b1486f811a03ea2b1ce791c9a158a434ce231c6d219e6fc8e1290cb37e470648639ba2379a430cda71b751df66d38dc08ef31df43bc48299a023452413cd011a3519f633e8cea902f3354675478d99aa33c2295c52b198906f60de8ca08ef7321c6504775837a326a367cc8719351afe35d88871c491aee2af88851c1d157e2af88811bf5157e28888751bd1144623b88731ba511de215877b1b7910ae21584770a22157c6b6442b885636a223bc6bb08ee21bc69646bb8d7621a468b46bb8d76219c68146bb8cfa2194676467d8cfa218c66b467d8a562184663452b8a1614ac658450b837a142c64e440986a6004c2bc8408837b138c0de8c8880632a040da81c30f1a29ea007c00f001a0d4402a83370061119623184648cdf0d544b287c70cf90dce40b8373126a) (ReplayFast.packedGroup 6 0x16c0c78329121e2a2240fca81015601e440f40759502029c03a881f84aa1c945b740ed97ee2fe405380ed04a91396011802100362d6a206c81f1501087e3ac878b0ec2008c010801b043e37d41ec892914ee10345ad8a7e881b2bbc44f87891b4633442c78cbf17c61d6427188f51996337467983e30ef610346648cd90f2a347452f8cef1a0a3464272852f1b5e22fc4638871119612ac2898dab1b8a23343c5821f1bea24a453b83db1c120f041e18b73069622140d48de30b023bf471985911dd63034529881710521de43be8ddb1bda23544708719146d2d6e36589d096af02845ab4a379b4636dc3e788611baa218c6f58dff1c06385c7088e2b1c4e38fc71d85650c6e1bac53988ff1d2626fc0b68e8d06523a1401b84bf06ed1e2e70e84071c3d1d660118021184a308c0a2813914ee296453c421f9c122bbc44f87891b460f8c5f18a5f19a2378c2c78cbf1c66138c47a877b081a332c6648cdd19b233cc3ca8cef1a3a34143cc8d190a5e12ac6d785131b5637145ad8db715de38cc44f87890b1e0f041e18b73069606a42c085911dd615cc2c587cf1b46297c6688cbf07c62f8c271877b081a332466c8cef1a0a346425585131b5636fc7048de311ea332c66e8cf30f2a34743cc852f1b5e22fc463842111963714466865111c21c6447f88851dfa37546f58dfd1c22389c71d863714e63a4c0b682f3137e0ca47468e85097e0ddc3ac8761110a24a41f580ab04aa206403c821e8eb300dc53b422180520ca210fcac716dd06a60d48a7e839301ec3ac41a9946e2dac0e48a7b0ae6163c3a380230042006c577889f0b02162c36582570d82094c11c8a7701261d8440c870f1226245c1a5846316de1cdc3c58391158e046c34781a9055e087c11082b0946f2dd453e8059129629e2415ca3710552dd65b5858f0ae62bbc44f89170ec2094c13d8a7e96d715cc2c78b6b04f629fa5b5c6c114ee1bbc5404b678c72197c543486990d2158a2a1ce8f137d07262b9858f03922ddc03e825105462dd20e4caef113e15cc2c78b6b122e2de42c7857315de2dac44f8789122e2d9c5418b730696162c03e8299052209441528a890c0629342ac83790392150a5bcc76104a52dde3608b7594ee1bbc5404b73913e24425b5caef0b162cb45b9876112260d2c5b54b738b1e15cc129827b14fd2dc643e8da296df141c160827096db2b8434cc86d0d312dae5228a7c96d3016453e4b67910a24a43b08b590eb3029c1294529950e2674294413382661d6453b4b65950e140c0c684f696c706041964b6184a201f412b4b5f9c3a288c70f4b5d99de341252aca7b0cd62952421ca7717f2210a4ddc75d0dd626ea0a4cea502912d6e37585651c7e38ac70a8e01147e37b201dc03b041207aa589c91b162624424e8c5bf13a11b2e13c86ca96b329dc02082a301e92d5e05d827b14fd2d56278817709ed168654585db044e16825a9c899113a0caa5a8c3c105ce0cc449d43e5806e0dda0e2c12f02620f942df40b18df62d32015c0b1005607122a4c54d0a912d3e07380eb0f6216fa34bc925112619dc34b832a969b226c4a587888e5329243944b4b88c6226c3c4465d912619725a4ca77125e19ac4254ae3912619fe49489128c5b3ab4757851b0cfd0c36186862c86f30dec5718378953b17cc54e4b478a9e1b4a38dc88512521c6c5414b239646245a57fc0bd017e0ca22c6c5930b1a2d1a282c5050a462a1c19689c515fd2d1e0b68a7d02be29fa5a2c885122d2d0e3758e90968329ec0dc8b02967f1a5c489886d0c692cf633087a096772b8c1f84b239226118c5914b398e021bfc19548818122024c4404abf823a2afc08f4b3781422362595c885124a0fc2586ca810e022c32594c0a111b92c9644283f496470d2c58b4ab595060fd455a83ee8d2b2a044c88694961b0a1412f8b0d15012c8602c83909497118c4a58a4b14f12c6653e8add95ba2c5e53e8051072201a42fa4b11809e048254dc17d15352c3e2b7837a812f2014359870e8127024c04b4b0394f615645814b0d900626443f94b0b8f7e28b450e4aa5954a29f2581c04103c51b4e19a86d29603058c13c86c095ff000c1974afd82fa06043c04af985e61c9a579c8551075278e5148a1c8e071bbc38189e315992bc64b18978957729fc1398abb04dd2bb618a830e95d701845544ae980b229e20ffca7d03fe2abc1004ae785460942570c6ef125e244a56ec0590d412b4655b837892f321ac4bc4acd94ee00f422580fc9593112c5474ac78e6e1d8a562ca8d0b7d2b0e030802d03fd2036406880901ea00f453b4ac1834606a454a4abd857629fa55bc03d06592ab6442892507d92aae38086ff0d3125c6377870312e12aa6377870313c603fa553c6610c692a960268aa38576106236bc393072e1b5c558878915431bec53c461b94ee19ac30d4a9f92b62a765248a1c93c71bbc37d89e314ed2a6e0b58185099e256c4184a998c8a0b042fa417182e2140c2684a9395060fc41fa808905ce0ca237ec44900ea0472061c0c30dfa29e2548ca8b1366226c3eb47358e821cd2547c2f30a9e0dda546c25101a60952542c2ed06fd29d609781311529061e0b18187106d191e54585b70c8d28e62a784d294230bbc26248438592138c37a8c0c86eb0dd4574837c8823221423184111235052675b875d1121)) (q (ReplayFast.packedGroup 6 0x2e6c2884bd98dca24bc48e4bd78b9a1fc25eac44b15052f4e3f0854f0a8d032e0658053106516ce2d685b3164d2f465448479179f15443b14bcd94ee24dc335870e97970d1433c4bc99b8a28fa306ca8b112618325e3ca8b1136208a5e2c1730a0613320d6c1af035a13325e1c5c904a12f062e68a2904a112162428a888f6f32a43db8caa96631a1c68245b58b6a213242eca8710ae2cc442e45059d5a3abc4e385049433372c6e680d514312efe5138a9e977b2cfc3e38b3896131ea458487a697772214492899e9773001419740e781ce03ac1bb4bb7858e153c2724bb584ae094c15380930e1d139606c84ce82bb022c272415b951216440ae815b0a8a153a5d9c08b01e92ec62b78392975f2a1c0ca84f0975b09f413b8a9497570d8c2b74ba9813a23520c6ca7f04f2063455d4ab1872e2ac41c94ba780b20e325d2ca770256207a5d1c6cb07612e8654588a510452e7e2e685b710492e7653c845d00aa20cc07384489737349c1538d24870f0e1c64b8c9e8a0b3ab42828eae8eab1acc387880515011d3e3a78755065d04de128813704a52e663718a788327088c2478192972f2b6c1274b2b82c205ac1f949ab830a05fc1f947c1924a2214595817d07d9192e3df87c114fe2a2c2ed83bd0c0e192a309ca870bb6184a37bca8b0af226aa18ec1bb0639102657f84088de71bcc37b832a972b016422e838c964f082c1038a9491b7236459388da97270cb4365808f10e30f542068871017500be017806503f519fe081867e972320fc081883a971f22842ff4b8d8f9a389a165ca7b0cce0b2a5c5ca8708f12e262f4832f10a6238a165c2cb14c910ee21d8a94958305cc2624ab99136252c4884a5195060fcc55c83f494632a3419648c5918a339c67948ff924a224c48e45a18b9a289c2d048fb81861fca01ac03514f60d44419832b008628c238cc71714a1196e32d8a868dd71c6437545678ace1baa289c56711f512ae255851288eb11d465b4387870e32e2375c6eb11fd29ce3758e928a6317847118e3c8a5f14bc4e485311b6920662978db08c6f14bc6d745e18c6e29ca2b2ce410ac90aae2f08a7e854f0a9c53d82ab103229da350cb170d41274600a8ac08bcb008c4e840fd94ee04b457f80fc8bc7178c2f2434186820eec5174b8791262c2a5b4c873151124ce54185c9126500ae0fa802a9523176c5484a6f94fe29244d98a6e863b02fc18e4a67837e299a3a8c75115111ffe3ff8a8096a321cc544490f867e243a4b9ca89067625ca3c3ca870bb61e1a204c00d08112bc61a18b688ec3014c3b0449389262d42453c8a715e114162928504932f265c540487590ea2a22236c09308d911be049846e88e70bdc239477b915e1dea5c2c9290dca245a437c86f14ed048e53c809d02452e0e52487f0970328b43eb4b7f891a2df6247832896f71efc39d4b799492165c5434b778db220f25bac24f02ea29ea5b9ca49150d2dae54485d10a7b153c29e4b69891a24ea5adce3f0ac916be2d7832b0602238a582c05710652bbe53b803701f92b0649e893a955f2504194476b8cd619b41bb45718ed60b3a244ca4d06fd121e2438489065110be22e842e875724a42b840c381860eac53b4a3794f2048c55781248b171c6447d407580ea29f20d4c445152901d6577889f0352244c1a5807514f6162c5224761817e06cc01a45738d862a1a0d4c58f0ae606a403a8a7b15960f54442876116b2163c2b981a900ea29ec565876104aa0a4414c8167125e24a454183c30af20cdc01c8a890c0617f42ac8a4d06f11e2e3c587cd1505016e02d8a7c9333252c48b48f59252245a46aca7902462ac432a487180e601dc12a481f94ee022c1f447399c4e1c265398e3b0c6d1a8e011801b0a0e0b0405b809d14fd0df6011801b14fe1b2c04e8998843b32a43518caa81c732a410e8caa80eb06a4577889f0b0215cc2c7858b01c6245c38482470e722a2403a873710e501d603a837d14fd1f9609c874914f11ce654481a90e12091c2c085730b1e162c40f873710e51c964cc8a7e8e1315cc2c7840d0b1e15cc577889f01c606a42c08709048201cc53f899914f91c261ea891706fa29fa206c095015609521eac07b014e0952192ca770bde2c1438a421f96d21f2a071ca8901c6162c39b887281db32a465587af0fc9038e2fe860315de1d840d4889f0b1e16042b9881f00ea03b42c785730b021d8403a881f01c60df453f40e38cda163c2b985810ec201d440f8d11150206a40ba8c8102f2227c1ea87250f42339c19280e315062a040bc823d0e4a02ec28387a914fe028404e82c106460bec53c8273103a29f42488195043d0f56577889f0f12153c5b9834b0ae6163c2c0876100ea34442fe8603110a06a40ba8c8102da09543b88299052233940718a83125229dc1f4803700de0ca41748a4d06fd03b61ea8a7f06fa2dcc3c4834b0ec201d4544854f110a03b21eac88512522a0c17983ea86fb008c00d86cb017602743dc421f8bf22a1a076ca7713020ddc07a84b3047a0a842fd8a4c81c73afc2c7857315de1d84206821f01da2fe45fb83c107862dcc2c080e317f22fdc5778b730696227c3c48761110a15cc2c780ab08060f5412a8239054203cc1be83771512180c56040e38ec21c241a58023003629fc365877109ca02ec07180a10e7214341608a7d04e6) (ReplayFast.packedGroup 6 0x30d454546478c8e2a2a574c46312962ba41c84b4b97962a224e8c01113a1179622e8b4a8bc700842f2447d8bc62a2a157c2a7055d003e05f800e868311f41a04a6794ce29f2598c0ab186520a65988a7e8ef320a43bc45b594f229d42da8a94962329e40968b10998f027c1944cc5810a1c4a653cc251846329c0a249c393863aba5b8cb7118b124e6182883c90a716fc224482b9c2e38447158e2716b6214a19ec09f0239032e19e80ca8dd3022437440838132020a0d9c9391055032e0d980ca99871f942b74c5f98be3ab2635c4910bf131062c58e2b18d51f9653c87e5188133063658272997f09ac03b8272904f341441343b387661b2a65ece091c21211e2f4896d108e0cba65dc635177d025e04b8a76997316dc2bc85a6872b15bc1968305072932de475884499671a243c64c578586315a429c709196520a633e86871051211e429884710b131266eb8c4899673a3453989be98e30b043fc4a0d941a31c2658cc250276308a657c56f0f0132b62e685b70da13196611813d18c92bde57b87788eaf3ab4757865f0a4a148c3ab4ca7800a1d3a652c2bb0239319e75289bf120e3a3474286c318cd328e5398ea4994301143874af798ee20a2265c4cb15ee131264ecda31b6e1f3c62c4c9b9b7e322264cca7f0d0e341264ac5930aee0942649c0c309dd0f3e53f82b5079d324668e8798991f01a45b14c8d99663112645c39b150905262b28148991337546244c87811615ba1d9c3b317593216115822d065131fe23184231235190e70a83711c56149c5ad84d502932d0c0a4864298fb37f47084adb95b609b262fcc5f1d5d31ee1298acb04a931e63448cda98ef1a2440b47d98fb2190a60acc1510c531d66d68dbe98e73754638cc491bf90e9e6e583a71b9931be00281fc98db2d0c7758c68895734642554083810620d2635cb5b12022d0c634cea518cf3adc3ae88bc98cb04fc54a4c6394f6082403181e489130ccc2444c61941a312262fc5230a4a0cb262ec053017e243a2dac2b90891003e01b800e88a30aa422885b498b711044264c5990c2218a41fc83f15e5315e15685e90d8e194a55fcabf14f12dee5458a2d16f531562df812098a72a2c1de864698a31a943d6832e989f0274196483782da20da626c6670e861692218c27d04ee10c456f4c4b8b2e028446d4b9b84f62e6a61fc2290fe528366db8da30f9e2832616c9290e1d1dfe3bf88bc916b1aa436488b4977f22345df4c2b84ee09d20c9c16703252f864d985db0fe10a5e67d829719f92e6e04e8274960f0d841974a1f8b4a011414dc29b187e17ba4e4c5d5143d011e0198046938727044e18a96923337fc708443b98461d6421d832c9123224432146bf9252222435f45b18b5616c454a46bf8dca252c48c45e19112252c5c245698b9a289c2634543985a150a2b1cb0718562f842f043e1960e2f846158b9b0ac627241f085690d7e38da4dfcc2d137d28ce6168b071465294e6158be114a5218e5838862885730ac5f08b9b0855235e58388d68ca32c1c32841bd97c206f22afcb0717c230ac5cd855e88ef2f8461584768cfb2f84615867c8d772c1c6158be117361aea3bacbe10ee9142e5f0850a85932f84164468998561a2245fcc2b117d002e615800b199a338a1b8cc2d06e1190e616864298932c1c6f54c479856332a622cc2b1991310e5838dec95bf0dfc1f381830d95011e02388328b4f2a2c2d38adf0b3d122621884889883027408f4c3f889a0dda065c039019530f60ba85b9098d075e26381d7099530ee21e899e8a2330ac5838be11b6e144245ecc2d112a22f261cc68719c92f065e08c37944e0244541452b98562f843ba8689147614aa149c2931529209e41384aa986b1f5c5998ba098670614084832c986302a40338b62985f05d45e14c2d985a2a1c77e8a4f1dfd30b677e82ab1dfd2c1e6f0889f1bc525562db8a8b0b9a255459a87d6853717bc58385d2852f0a6c14b832c90732a0c4448929107130ae65f8229198130a654485590a8929ae53f8ce719e629aa114c22914fd309e2678acf0995308636587d280cb01941964bdd9c4e2f7260fc03f07420de260ec03f0da530065a18ea4856f0b1415b896d138a153c6004c1b808a0dda1f2c44b07c930662258c04982f0bcc1634c038e1a300a60ac861182720a43bc4c118ee22d1e196803d168d302e019837898130bcc60440458cda011453d4c098b6e133a376c6ed125e21b448a4c0785e60dfa602c03d0701300e365832d011e0962600c5b705e611fc2674bff99a21a1c66c8b5c97fb2f8453c8c0f0dea142a5fdca8908fe181c4b94beb8dde2faa41dc32b16a620ea5fac33507192fce46e80a102392f8e0b6815e90871b2c13a44e397c2138c4214be197c2030c5f14b3199b633bc5984bf18c6e370a323c5b708fe191c56f85a693772d6c4dd49df8aa2277a5f7c7bb0f7a0caa148c56f052229325f6c17304a5138e27182c914b2303a5f5c8090a0d2fa62ac853e97cf06fc0e083c48e2b15242a2443b80be019c1bd43258e2a17bc1928045054e078a218c43108752f9619682f10c2d2f7e2558d051a312f763848e8c82d305a42634bdb83460fd204ac3ed012a0fd22f0cb9b0bc215a44e483e10d7e38f2255cb9b09551de65cd87788f332e6c3cc48c997362322210cb9b084111de5cd84768a23)))) (q (q (ReplayFast.packedGroup 6 0x2d663b487a08a1f06ac28785b496af29e453f87250cb204b43654a6d923e260651d8c8c829b04f40a687fd04a90ece53c8383076615ba4bcca7905762ea4687490d9d7e1d720c5c18b09ed1afe48683288d4b084c0fd42d38cce16941698a648b4f1a9439e43c7845a01fa0a8c7010dfe25e200cc01914ee054430385e082a30d5c00c8a770b4e1afc0a8847f068a0f1c68046bf88fe1afc1a58ae50a89169e2dc847f0b4e181c2f045a78b4e29fa438c08b10e11d3e150874e803311fc53f82270032181c1ab89530b722f8c65b47718d92236200cc88908fe252c19a8ae5158e0bbc2dc801905821bec2838789122e0f6c153880314fe22143b88777168d0066444801908fd1cce02d80590e651fee0da8be880330cd400c40f7854e202407b401980322b942a246f1861a0e4a12dc8d90d0623b45ab401992961bec3c48917110a006400d801d003e2d1a00cc01904b6009401181611761096e4a586fb0f122e1448b801906ae096a228ca7f0bb60654135425b910a29fc36585fd0c06089c2dc8be305d22da40e08329010a342c2ea85810bba096c1c98981061a1a0c46c88ed0142182c03f832d01ae02ea12dc359149a0a8407a825b028211422b6ca7f0bb629b225ec80317de1fca228c1730659006600c8ac715c90f6e1138a7e8033006453f43c999b22d74255401980a2089c00c8a870f0e176c0ca817f198107d62ac83c881471554228401980322b942a24019844e1bec37880190ada252c2ee891705de249c37d805b00b2252c62b80510d96028c1b181890c162e2405086530e66143440d881d059a12d426184910d8220bc4eb8803040a1fea051c051065a01443658057097a130c174896f013607d200cc6f1044e016402b805106ae1304310815107b6006468582ee80330ca41e5818f07a209ac139801904f6028a48fc77b079a31120fac1f504e91d3e10780068de317f4301822700ae0164028805b0df60d5c2dc8be318ae17844a589170f12247c493888515ca0ba417786f10652021468585dd03ea09d4050809b0ca61ccc18d850d168e23a440e836302e613345c4874f04b6200c16686a516b21b143e887a883eb07d43b14d0b8c4201b405b435786ae11fa682c4630d4131562f98af290a729e405a88529823249434c8c7e82f729e40bd885286af34141ab86ef01863042266c1730d8204242664c11866a29dc6088a7914fe0aec6898a7905760164487833505de2f4c2df809f11a920de53c817b18a906460df822b032220da0bdc16102f60e625d4ca7902562ea21abcd05182229e45fd8893066a34546828c1114f22af4449833500b229fc1138d0b06fa04ac04e815d1366047c476846311c60c3455883570a89342e6088a79066a34345fd8c1114f20cd455e8d131a1e304453c8335017a151468083571a15345653b8929122e118c59083570a89344e53f822718ba09e4305809f17a527864f085449a1f29e402c85bf065a15bc224803d15d215d41d5888501f133e6543818b0a0613da3bbc27919f117fe49286ff0e02224c2f98a490bfe17e45de85e902971ddc0a54d0d82c205ec5584d0598222fec53c8abd11260cd42c985830b220df4366858d1a0a29fc19a8a79198a31742b783291a17053c5584d0594ee24a431d84630ade2c82681c7370ce534065308cff0ce53046608873716d130465fd8d0317f634042c985770b06224c6084d038bc229da608ca7f0df602c44a5891716a20ba41778885038206fc194808518221efc68182a70a0e0b043668b470036026c05b4d03910a1dc45468b469823221453f893f0d8a00c46084d01866a15145724c118d9a304219eca79038206fc194880106792f4e1748bd319ff06fc1944cf982e61b0212cc2a104b1254e02b89528f6b11fc2a24367841e085419642d58f6a1a9416982d509220d9a67bc7bf10062c5259ac7d7166a1cea678ca790256048a58ac7f3162a1fe2676c80519d71bbc3f94ce99a0a1e6252fc817105212ac40c8dc31bb2311c70a8e2b16b62d0c4df8ea51d1a241c384890b1c4e0dc470888911bfa1d746448eb71b7e317c6d68a5f1825332e31b8cca827704ec1964bfd94ee2fe45fe4ce396b61baa64dcdd911ad2c0e53d82a31605316e6db87cf193517162a881750b92134226ac5c518b50dc61b884d498cb31946124ce19c4e1592614c33b185110be060842e99af20646e14cd59c52159265bc3c50b4d08c611887128d6323ac358497992fe25e419546af900210ba0dcc6af196d064e0dc819299a736dc6d68dbf0f9e32222f6c2310bd914ce06186fb174a29e2284c5090a65333e0618998834b069454a4ccd85921b3a665cdc3199337646234cb99c12219220ac3c5082932d62de809104a9326667388169887304c5194b9d8d522db25c8c04f00e11a2e6688cd90f1a32622e7ce171c550d9e345836688130d5459c43b784620a721d9c09d157d0a465d683b707650a3e148828f14990a7653f82bb0b9d0a4e67d8cfd053a0a4a063c0c7068e2e72009c013002a1022464c86b051a2e42297c8c90a5d1086210852e9197232446545278842232a1b8c3710a4d14261b8850891af310c46b4c4d9886380a623cc431c0111d623a8c46870f0e1c62347999a3e1e62622ccb51889287e50f8a76986b32e454547558eaa29da385c2a70e1530ce6268a769797) (q (ReplayFast.packedGroup 6 0x339c53c82bb1d0a2df413c860b013e07fc5b44b7d950e06543e68e091dd22a2c3778a711c661a5c6d18d111a3d2d1e377896716d129c653c82bb00b211744008a70967b1b9c4b34a71867a112437e8065040529064d688da93e71f345fb84e3115e0e1c66e8cf31a12002c4638c910a5e2064467865111c229dc52c86cf0d12205c6098dad1792311c70a8e2b0a2622f47138e111bfa32243be842b1b46303449b87230c7d27b645e8e271c22316c6fe48bd8aca2d0c75289071d6e22f475f875c93833ab47578b67138227b44fb49998e7e30324b9c61500a21b2c196809b0b2d20de53b86e3101224dc5e6863f11721c8438e88de898707fc19480570c2912d64048a8b111a12d45138729150e065427b82ab17c21f5c4b1897512fa2d5c59e863489671b9c3f944af94f2117415d80591516289c53b88090fe21f5c522896512c61b9c31a866114ca16943f281fb043606b6109832c82c305fc0b0417b858233fa07bca7f00322a2c44680f714922e041778ae505d205ec24284830942126c25187f10e9608a43bb86c104f61b2c2b78051139a130453c8c5d15fe16fc261832882f729fc1748ae505de12bc5f1883700322a2c4468a7f01ee29245c0872905e637cc66888bf0d0e3a143e787cd1c123ba4259801901ee29fc39482e915ca0bbc545888d14922e0421e89530e5a2f8c4d1832906a6021437d894b02f61f1c33482b50fa60a9c15082a90a0e0b044b986050852108c03f80a106da17dc0b986cd061a0e5c0d68a4c896738cc05885e118ae252c6d18bf906de138c457838719ba231475f8b571902344448f852719ce29ac5ff8c91095618dc6d58c97119e371436786510d1212ca41bca7900b20aec62e8aff0652027c32c812d0b7e1b2c30544c3813e1962260c2290d821b2c028877704f615bc3788a49111a1a0c45684c3010a094415484c104521ddc13d856f04fa0e4422b845b0c3d130e0ff832912a6333c02544c18df62662259c8e1102e162c62144af844a348215ac27905690dbe3d787b717110db6050809b0bee15bc19680510de10da63e98275054e0b04520417b962a1b1440487d314e21b2a0a9c051072103de543847914fe345407b8a7918ba0aec02c8a87032a0ba43968be315fe0ca404f86590b7e09e413a40f7803205ec1798df305de054c00c8a8b111a1bec4a58917110a17845fc84e31c6603dc6d18a7f0f9a38241b48a8708f2065425a8a2706da13dc1148a9086d33a147748ce71a22347a0bdccf71515054e53f8153150e0da423c4153950e254c53c82bb00b2117455f809f02a605ec5e9415382a62df21b4c019151633dc1748ae514fe34544a9843d01ee2a1c0ca872d17c60ca44d183691a1e13dc18682ab0a8a252c21489f311b50da62598503095e0da21b6c4c109861ddc1b4c6c1056b09ec5a34265856a30aa07bca8714fe0064545888d06da0d6c1328a8708f2006454580b112a60dbc1b48a7f05d21cb45f1832913460d4c04280f7162a1f1c334426594f2016462e8265170a249457485e51a1a0e4c48d80c30e021bfc0a7869906aa1f1c194809f0cb216fc23c8a870ec6344c67c8a910b9a2f12132ca790576016454381950182117455f88370732027c0a781ff0652080c24780e9019e13dc132815e9a472a1c27b83cf0fbd32de53b866b126e2024446863f0c5e33fc390871d117217e2334c6fb129632da2d3c8e50bd219a42d3416182c213ca68bc46308ba18ea65bc69911fd2e0654587bf170105ee543819514f20aec02c86010c0a030422e812102f632dc0988d1719f134860ff8762842308441078a948c8731343214d1f8d0e3344457838719ba33cc6848c910c6e2a1c31c8e9b117e231c2938ebf1a32320448f8bff095631066d58bc91b8a311c4668e1511ae23c46204d1d89fe13f428187df175a2544127808b028f051c1964d1b813e07fa68cc1b517a1345e2eb833d0b6a08441014729951622343944d1582fe05846874b8b94922e2a689ca8b111a289c39d87d7110e20841a9814f03fd187e54a8bad054209522efc5df057a187a16ac66905aa1e92687ca87032a13d2685c0eb151933fe40486e30fe932de0a7838c85030a045264be9865a15bc02883988f970aec30a46ab8d56265c05087ca97571f945d54bcf831207ea5abc1b5179d2d2e4a586fb0f111f0e4358bee8d7f1cdc33c43d194ee1acc30d43cb8e6e2d2a1abc55b0a8907fe0e08cfe829b156c3b14019866a0062035c0b901d207fa00cc5b908fe006453c805906ae2fa430186070bfa22245ab880912521bbc2ba8d0d071a0e440a786bf05e62b941cf839d07422b1c28387f3058208a453f8be3175a15b4187831307a20f2c53c8aff058211fc02c85d5149a2da40e08329013e01ac0a6811e8797188468583ca8d7f22241c6814f07221bbc4948917101211fc5728359158e141c3f982c10452047453f87c317c61afa5abc47f003229e453b82e916ae2bfc0df8b6896af006453c82e914ee3174642847f05de16e402c835716ae0ba400c8a7914ee31746428be90b0232dc6628a7e96af188465b806d16ad33060cb8418996f0ba453c8a7718ba321423f832917c629fa290c4fd09fe2d7228dcead1d5e146c2908b5c852b0a6414a832c97d311fc572854483ab06bc0ea882e970b0d6c5904b5d94f229d454a82b911a9) (ReplayFast.packedGroup 6 0x27c0e28a7908ba0aec02c830706120cb419e8186838b071430085550a89061e0c3832893db067438b486394fe2764008805710c5276654582290e5a1f5c1848820939b1944470479792ce1e5c4cb41b393b606ca09aca7f14f20aec113837d013a175408f81351529272653f82270d9615b454385e9108e0d8419686cd0c16177459449998a960e7c3c040a38bfa028a3a7ca7f0576089c3a749738b0220f2138ca7f044e1754138474f873e0e841cd856f0d961b342ea85d9149a29d43a7427184fa09c24a3c43d17ce10ba147c39b07420a3a37bcc850ded21c6543848b18ba29fc11386130576065414e8307061215b44b786cb047a090401e8aa8905316f4048844b0af20fda321cd11123e1f34704868306de26b41e68e99095624046d5890b18b6190a1e6cce710520f34344450f81361c920e2ca7900b204840988a871a1e0e6428781c490c729fc54582290e5a1f5c4cb81c105821a6a42fca7f150e2a2c5d7882117c21f5c3e48886908b1b2c1d48bac8c4b29fc15d822700b22a1c3098309060e065414e856d03fe1b2c101862504320e4422c8bac906f06d449a820290570c7419447ef91122d2a0f6ca7f044e026c39285d90baa2a544a882a104ca05040f68006852b1734360428f852a0a3a3dcc0590f711e5e1608418874f0c1c2df40d59912334c1d380d5052e304a340c2bb0fc518be1a986c913b23402307c06d04d518361f18c8d192e327a304c4c10e621cac2fb421d8f5e1edc10e8947140517be28084a9095a34722f3ca771186230421a876b0c65169e072812889db23a42d344c1861a2e5225ac8b911b912ce4e48548894b061c183832c8947293438b837e80330cd400c44a195161efc306447d94d62ffc64884ab0c6e310222fca8b0f7e28b459a436d8d9621c4196413b94f21f9409d431594921d2a189c22317c50c3e04580ba848b0ca43968be281ef2024259401980323ba45458e090f9a223407b8b1b0e6e3afc64b830f14f2303c02c82c9115e0e1c64f800b14da337c462835908be121418a8b810e961fc47428a7f19ce29ac11487ef0b9a128c15d8bff1a221e64255852f103236dc6e188cd147e235c4708245062617941b642459b4609141798dab1c6637cc62d858b188e37f4415445f81ee2b1c572436d84f61a821acc69b057629fa18ac729150e1f2c53f430f81ee325c3c28b1b00322a2c44687cd1c123ba418787bf0fde18d46688d1114fe339c0008687117e231c3e78315090a0bbc57282f308f2120c250849b094612946f98a871d323ab47428a490d0a1fc445688b906b229fc3df822909821b041cf89cd0d950d665fb8c33179a18bc27185e91b461e5c45787af0a4e32041c38c9f191a1b3c66e8a6b17fe1a2464884ab102e18dc6d58c13119e2f243be8651188e32244708e151bfa38ac70885131c4e22f218ac0f70e6e2da2189c6c104a6024c5e6430f81ee1cdc00c8a8b16d212145c5874a82932a1c0ca84f681ef0064545888d05ee29fc07b8a7710120bbc1798149090a11e425084a316f62a1c524874b04520c3c53f8019151622340a4848516f6339c07b8479150e29243f884a51d0a126c7568e9905e637cc3e78242861f29e402c82bb048a1bbc49483ab1a2e2ba41d086cb04a6024c38788450bde199c5d585e8848b29e415d805909060ba422e8801067a047404f87e110660d6459042438d0e2fdc27188af070e334466e8cf31a12002c4638a8b0f9a38247748d11196e324464b8da30a5e18dc64f88cf14da19445ff88e1095636ac5e48c471c2a38ac28989ec82930bcc6f982e915ca0bbc07b8bf709c629dc53f80191516223425a8243003229fc07b8a77096a3a141798df317ee138c45788090f9e2a2c4468e091dd20bdc3718c33162a1efc3e48cd119ce1a1c6888507192e327c5368bff0956091407b8a771a2200645458809162a1efc53f8ce717ee138c4578c97193e29b45ff84ab0d0e0e1c6688cdd19e6342400588c7192214bc3718507103a1ffc114817b186612d474282f31be61f3c44687cd1c123ba42e68a25144227ec0a488371b4618dc467865111c236ac5e48c471c2a38ac289830f15ca2f8c74282e905de2f14261897305d22f8c57285e1098606543e68e0905e637cc3438ce709c622bc1c38cd119ba33cc684800b118e3444648852f0f9e18dc467865111c2325c64f8a6d17fe12ac6d58bc9188e3854715851314b20bbc44681b519023afc22f8c5b1bfa38447138565168626fc746853110ca315c4a5842d0852108c431836f06da217c23b827500fa2662187ce99138227b20a4c019151603dc53b8809162a1efc53f84b5150e18e474d89fb0d0e339c5fb84e3115e0e1c6688cdd19e6342400588c70dc63a141798df30f9e22343e68e091dd234442838c91192e14bc64f8a6d17fe12ac40c88cf0ca2238441b8da31b562f246238e151c56144c4808a870c723a6c3e68ebf18b637f4708890b1c4e05241b842458d0223ac2f48b670f5e091452487f10be62d5c3308c810b4a27cc390871d14823a62122cc970d0e339c3e78e091dd23a6c4f98a451901090e53c805905762d1c11487bf0f8e1f245be824314f20aec02c82e908ba0cf45b442438dde24a41d58d1715d22d442a28bf5074207fc365809f04e213b4121830f06260c5430785e70c12091423e4b7d97c6))) (q (q (ReplayFast.packedGroup 6 0x14d42638c2701b2052c53c8a030e6e2c840c185bf020e030c36283650ade0d7c5d9410794f22c840c185bf00b2048453f40ff9b461e043e7856f074236ac467812b07b612945e488d713a220f40618c9311c23a6436282c10b1636dc5168abf0766164c03c8ce51dd620a46f98a5e80c711fc00c85b905b612cc29a84c7184e03640a58a790cf6052c53c845908c611fc00c85b905b612cc29a84c7184e03642fe86031406222416a89250f12246c06186ff0d320f2c231847f0b72028431281070142030c22c8463003211fc0e087370b720c341858ab100c632141ed818303560a8419687df152a000c54381af0bfe1882031cab1107a060c0ff83db010a0cb403180fe8c4b236c2ee8a7f0c4a089c2fb8620879718bc53c88d50cea0f2a33dc7810ade0e0c41e83da8ceb145c2df462f857629fa259c47f0a9e1512252ca79174a0a9c30743db837e07040ff8083990a2bfc04143cb8b7229e423f83c711aa2d740ff883d060a16fc0b9851f09910e9650085f485ab181c33c814b14f2181c4a340eb94f2030415d8121044e2afc07280eb09661c120a5c47f0df6052c0188b6882971bec53f814b08fe00642dc83db0fde0a742a78ac70d89052e37d86070cea052c01886788297181c2dc847f0df60f6c2cf888d13ca17741e586c513520b6c00c8b15132e1ffc405881d14fe0a7450b87770bb20d5c543894b18ae23fc317886d0d3217cc54e814b14422e2400182d506da05e425284c908ae0e940bb83968ceb181c5f386788c1f29e402c8c71089117ee1c885bb82ca0e3227dc30709f512ce1308254894b16e423f81790762131c13b84b288df17e447180a106160f1c0ff42db88fe0b6c39b8b6888d724944cb89130f120b0434c84630d5604ac35043a794ee2e7430d42db88fe2d4416d8ced14ee200c3f986ff161a2c541d3897f08dd0e9e2358019074e14d416d8ced14ee1e044018b1514f21fe416088fb0bfa29fc5d4874e88df21c453c446b874e0b6c4018b1514f217f43018a3d0ee611fc42489dd133606d41688925109228f444486b112da18921d3c47f0a9e151216dc47f16a217ec3038a4114ee17f430184a50b72006429a82db0b2616444ad896312ca2a1c59c89d10d8a07fc51683530d2d0b6e2fd8a4114ee06d400c88890a6a17f430184a512fa25ec4bb897505b617ec52086a514f222240da8059094a25f44ba892508d611fc53b8a79111225dc4bd8881124a01642dc82a708de0a9c53b888912ee25ec44080590b72030c37f87010cf625fc5468a870a660fa41d38bb088df265c2ba89fb05822afc53f822711d21f4a235c8fb0ff21fcc3d082c110fa31fc47289d885b7183c3f982d10f421bfc380866d06ee11ac3c7844b0cea1b4416d85bb08dd23a613086208d4b17ec3038a4114ee16e400c8b15054e0f6c53f87ef053917ee23f854f0a8912962dc847f003212942ad89dd13c21d8c30185fd148229dc3c0828f0bf6129423f86a513c117ee53c80590c1e23ec3fc82c10cf628b436082a101ce12dc0b98a4d089217ec32a460f8b720a9c516822714fd129625288e90c0617f43078a7908fe25ca307c47f0c1e2d42520c80919d5280e377896692e72efc31246d785823302307c8e90bfa180c2528a7900b216e423f80190a6a183c47d87f90fe60b043778a770cf625cc47484a514f2183c3f988890dfe1fe416088fb036a016449286d713b125ce4cc8781145a0a3c1ce82a101ce1b0454a84490caa12dc0b985fb870615bc03c80990bf625cc0ff49d988fe29e43778a77111219ec02c85b90c42177453f8777198a2ea42b78bb103fe1bc4574830511b216fc05086588daf239463f8c1110fa2d6233dc22714fd183e47485350bfa180c2dc8019054e202453b89d9145a23a4252880914f229dc3038889124a276415385fd00b2280c2c08a4113f614cc53f874f05761bc436b815102ae19ec0ff81970c1d29062fe860314f211fc3124a039112202453b82a714f201642dc847f003218842ee8a7f05761ddc66281ff107a0c2c18283b30b7e0db4574803d0f12236403880c3140528b63c0828f0d821f4c0b98c8693f706fc53c8059132e15d416089fb0719280e050812693f723940ab8afe93b3089c53f48e988fe153c2a248e5823a0e34036815703fd20ce05f88328d4b181c00c85b9162a0a9c4048a7707b629fc3f7829c894b2c542dc8019054e202453b84a50c0e0f6c53f87ef0539129623f854f0a890a763bb854f0f020e841cd836c80ef29fc15d8059150e1e1c309856d032a1144184830700ee042414e84a4895f062435244a583fe0cb410d8202891f01645458a270e522a1c53f819506121b2c18d8963091e08a431a827506a2027c04e832903fe1214252448f95161f5c4b3869a86372a2c39d87f1045229ba0c3ca7908ba01645458a270e5222345438a7f032a0aec0c38485091e123439d8be104520df43668a710ade0c1c1cc418794f229fc15d8729150e117402c818706360c2419e861486372a2c513888d14fe1ca4543819514f2117402c882110be0e643c2839b095d0716114869483672a2c5138a7f0e522a1c0ca86e3101206cc42f88210f0a19840bd8cff0ffe299413a881d014227dc46f831b11d223946288490830f2a2c513888d14f231743948a8713b20aec02c80c108ba177c5d48b11023a) (ReplayFast.packedGroup 6 0x642a78781037e070423f808300c600642a7878100121cdc03486fb17f6200c283881d10360b0467b847f1112252c48b8545124e1e3c30185fd0cda29fc1cd83a1036a08a423f85b90fa21b2c31087a10f5215b42ee85d506462a1c52684910542085c03b846e810729e453f82bb00b2028c3a7802101060ecc41e407781ae001a034c6fb0a9e1e041cd83a1073a2664114847f0b72028c03482a71566039c2838a7f05821b2c3bb856f03da22244a581ff0616046412d80a10bba02da034c5b904520a7453f406380122494031889717ce1fbc53c805900d21eec3de8a7f0d320aec489891b0186118c472406980d2018c5f381bf0fde29e402c8925001208a415388030fd215d42dc81f3071a055c53f8aff013101a60318be7037e07043f78a7900b215e46f98e09112e344439b81b5001216e4034838d02ae2bfc47282bb14fd01a664083e3070e1fbc60782c9123e337c6688cd919ea1e5400588c5192214bc53c86f51b6e1f3471989250452118c2ba891b01861bbc37f8ebf10d62fe434c8bbd14fe339c52982dd1dd60aec343877717fe205c5d484ab1826286440c8dad19a6234c6e18bc9189a37f432888e71c2a38447158e2716b61c242b38a730a8628cc43489dd10ca2dc43d04063924a00240318a7900b201a43dd87bd14fe1a6415d888900ee002403487bf045211fc30385b90b3d01de489891b01862ce4231811d0002346a034c00900c629e402c8925045211fc00c85b9111201dc034847f0b7229e4492822908c615d40618a7f057633143bb81ff127202b408c406983e62c8453f82bb198a1ddc55f81ff0b7e0274000832d177a0ea403483ad0c42167c2ec85d504c217f430f8a951566001a056c5bf0142235203bca7908ba01da031c0630fdd02663bb8b1106d901de53c8059037e0704303842f01d629fa031c5b9045211fc303859f0f8e1f24334400988fe01dc23f80630012030c0188b688013002423f8b5080ef29dc5018b68801316e404c80630012052c39b88030ff20b0453c805911ca118450182db08fe006403b854f0a8a133c2fe85170a3a29d204cc0630012052c39b88030ff20b0453c805911ca118416d847f0032041c0318a0305b6006403bc47f0a9e131c126824907d10026031880308fe153c56388fb001200642a7878107420e6c23f8ac71332018c401814b14f2016416d8077001200642a78781073a0e6c23f8ac71332018c401814b14f2016416d87f9058202b41ce83a10736153c53c805908fe11841c1883d03fe02645db85b1041e080c0fd40ad889204bc2df8bb70b62180c2a240778a8e180c2fe87f919da0b0403b814d015a16fc41e83830c1d01de1ce8a7900b216ac2d88b5d14ea0b1c2b781af041e01dc26542c780e6046c1f440ad94f2317402c814d058e02640568328840702e405984ca813329e42df832d013223520a6c1af0992033c03bc0b3040500d627284c68013018c40182d5029629e402c8b0d0012030c01887f30f06040c235400988fe0b6c0a585b9006a01dc050800916d1041e0978131052616fa004c5b900c60dcc401814b14f2016416d847f003206d439b87f90c1e0b04097813111120e340f9830d0b7e0d8c0b98293098e002430184b90ab6177427688dc80ef29e402c8019157e0afc0f98106806b052c53c85b900c6249440182d500b20b6c23f801908c6116423088890aea246c06186ff16ae21ac34c899106aa1d9c3fc82c1061e028408c8035003211fc2dc8119038207fc6428cc514fd00d60a687a705a20e9401a85e9190a17e403b430f8b7229e402c847f078e195409782930b7e24e40ff8329029a00d2149c173098e132428f854880c7018c23f8b508107020c194410794f22afc51b82b9026204b42df8173098e1324083854883e716ec59041af81d202e41014119907a0c2c40388db0bba18841138a7e820f147c0f981dd0a3a16fc187832c80c716e40a58a7905b611fc00c87371406018c0838119020e018c0a58a7903821cdc2dc8059124a27ec590838d0186055c0b288e503fe3214160808500da1fe451b82a7158904662a78bb7184e1e040c1856f0b7e129406180750a89041e0df81c100c615e46f9814b181e0b24457838719a233740da8c81123e336467a879514f21bd45018bf914a61a2c3cc8d110956206400588c50a5e1f3470482d51c660b6c74281af029629e4230845908c606fc0e080630af237cc60782c9115e0e1c6688cdd036a320448f8cd919ea1e5437a8a0317f2294c34587991a2212ac40c800b118a14bc00c847f11121f3470485b905aa38cc16d8e850f1236dc75f80c31b86233451f88d7188e238470a858b1c562d6c5a183cb0bfa14d42c8858f184e3bac2668a33020e046403681ff02ae2ac40d582931826205c6728ba90add041e53c846108b2146c2908903020d0f2e23f854f0a8906be6d187cf1b56233c5e488d7188e238462d8e150b1637f47158e1116b6389c5a187091d1a06bc2c88ebf1dd626fa0d7c47f0a9e1512083ce9918d103fe25681f30d81018e0a58c0f059222bc1c38cd119ba06d4640891f19b233d43ca8a790dea280c5fc8a530d161e6468884ab1032002c462852f003211fc0e081bf0f9a382439b85b905aa38cc02c82db1d0a12cc30185fd0a6a3afc61384c701b2018c07f806308fe00642dc82db0966)) (q (ReplayFast.packedGroup 6 0xf8c1c38cdd19e634246488637119e2a2c0768bff095636ac5e488d711c21ca4742888d0a9e2b1c21e80d71dd2265c58a83d3166a207430488091016325c3938ebf144230345fc821d0eb211dc288842b189237fc6268e171c2238ac71385130aca2d0c4df8e8d0a6236dc2af411998be18b415089ee814700240038a8b1492002454580a30f8e1f2433440639d0a1f347048db71b86233451f88d711c2162c0318a331826205c3448a130f6e1d5a051c00901ae028c00340ed911a247c30682c901da3034260868281472a2c3a5896b111a2cd405186691515028e4d386c91172194a036c009000e29fc08380190bbe028c0048007151629240048a8b00da1f243e386688147153c21e8953158e1e041ce8729184e13fc04c87df0232022c0a082290e5a2c54578870b084e151203fc77706d901b60048a8b000e1d2c4d6896b01ae223459a86831172269c3344007950e11e45a880091516035c53f800700da08a453b8a8708f206542ef80190e6e05ec2a7807f014626cc410813309ed028e00480d7150e11e453f800700da06d439b807f151629dc4048c330a9e05ec3e48229111a06542ef801901460c3434185e90266309c2d087f1110e25d433082e28147051c5438a7f0f9a38243438cd1000e2fdc27188af070e337400480d700da339c6798d091a2232440da8c81123e2ffc25588190e6e01fc6d18dab179222fc462852f0f9e233c46b88e114ee20242a78c970fea05ec1148a590bbe0064231845d181a14ac40b8c130efa3224051830d0706236c1bf837b0e3a1134336884a828f2a1c23c8a7f0f9a38243438cd1000e2fdc27188af070e33740048a8b01ae01b46738cf31a12344464881b51902247c5ff84ab10321cdc03f8da31b562f2445f88c50a5e1f3c46788d711c229dc404854f192e1fd40bd822914b2177c00c8d0f09fa1404281843117d2165c04d809d03fe3034000852b0c6a205c3308c130b4a1df43908c89014504ce27e843109b209ca051c7cd1c121a1c66884e3115e0e1c66e8ce719e634246888c911902247c5ff84ab1032368c6d58bc9189a38547158a8b192e29644468a8708f218e474d8ee91a1e13f421885970366028474288df0a2622f40768e270a22246203fca8b0f921f1c334406d94ee2a1c23c896716a1001e5438a7f032a177c0048a8b08f2041c03f8229000e26cc3e487c700320f3c4d884f709fe153c3348488800f2a1c23c80070ec6153a003c009151601fc3e487c70452041c53f8a8708f2177c00c854f02662a1c23c8009151629fc39b81c100fe08a40038107111a177c18985a10fe2258c0a3830d06120c1c1948085029602141148107032a177c03683690d96014405183908297268c44688350142252c46c414784522a1c68784fd0a0212c425b86c1108a0e5a099cc2709fa13fc08c824b0cd21222051c3ad108901fe06b8a7f132e0b0454384790032153c56387630a8a1b144b3807f150e10a4578407f83822a1c23c81950626268c261872d00fe021403682650145001e0838a7f150e11e40ca85df08c6115c00382291a460aac2eb81191a1e0c341c1830711b602841328a950a9215ac10c86cb0b2e07bc3b1400788ae041c53f800915162a1c23c888d0bbe035c00c899702660b0402880570716343c41084fd0fbe1b6c4118bad054227bc0a085ef0e5a001c57881f108361ada099c019150e11e453f83130266107457889a28267065406b899705821e5c30a8a7f01ae1cdc3628a8708f2006420f807e823313f428085030fbe2eb44a882a113de051a083c54d0c020aa426a40d780122a2c00c80c301ae1214240847915ea2a1c53f86fb14f2016422e82bb0dfa047419e888d0e52292404f87f10fc2173402581f3065a040e0b981af098903ae0ba8ae681af030c0048a8b0df629e402c845d14fe0aec08e80a1015a130448485f6815b29e422e805905761bf40908a87015a0c2419e854f0fb502b65438d0f0732019c36d40a394fe2a1c0ca85df14ee1f4c051827d0866104c2a4854481472a1c3e980fb04f61b2c36d830709e90266281856f180a1b6a041c8870e7501fe54381950bbe070453b8af103fe1cb4042807f0fa60974130865b01f610cc2208d2280ef2a2c2f9831480c738243e68c408013006423f80090452018c53b807714f2016404187bb0d6629fc15d809900ee29e4004808314fe0aec02c806314ee11fc303845d0dde153c2a3833d00022fbc33089290ea9026649486ef07a226943fe866d059a19842a7837b17de040c33f83a30002245c43982ff03fe118c656809f0fca114408f856f150e04cc1b18847176d020e23f8b5108fe153c563806314ee2fec37789290b7201dc53c8059101200241148019036a141c53f82c11112245c2318b2103e60e341d0839d07460e7c186808314ee0d8c5db82d31391020e196809d06fa1f9408f85d910960f5409a823f0ed501de0318a770bc22fea031c47f00c62d42034ca79089207cc2df4063801208a423f801900c6153c3c0806900ee29e4051874f06fa16042a2407780d22f9c44b80630032153c3c0839b074206d439b800908fe1bec4a58917124e1e3c33680771006141c160881b103a15142c08a7f04521f4436580b70f421ea42b680a1064631ac54340778df6153c3c0822908fe16e453f87770ade01d42a2406980c6) (ReplayFast.packedGroup 6 0xaec5d480630e021bfc54580830dde29dc0618a7905762ea402c854f1516224c543806d184e140428180990b7e01a45d884110cb20c2468d86bc80c71e041d0839b0ade1b2c0b98569063617cc4438063150d020e2f980770c6a2154464406d8e021bfc5458893144e221c036885f0c6a0c34464406d9516289c04140638db6309a015c0070df6002454588930032178455c894b14ee245c2a7878f006e00ac3c28783158e121423c87e1150e0d4c52487f1115a16ba015c0070fde368c66888bf0bc22fe427188af070e3374462801914ee1bec0048a8b1126252c48b8bbb1902247c66c8cf50f2a232c2a7878107420e6c14b8e331dd229fc015848508f22a1c74c8ce70e5229245ff8ebf0fe21e646888c97118218dc25586cf1be6018a015c0070fde368c66888bf0bc22fe427188af070e3374462801914ee1bec0048a8b1126252c48b8bbb1902247c66c8cf50f2a232c3e787cd1c1238cc774802b0e52315c524836f1d7e3a146888c91079a18dc25588cf1b562f2446b88e10b16316c6268e151c562d6c036402b814600240038a7f0fde368c66888bf0bc22fe427188af070e3374462801914ee1bec54588931296245c5dd8c81123e336467a87951196153c3c087cf0f9a38247198ee9070636dc41088d313ee3afc6888c9119ce18dc5ff8dc3095637646d588d718b623846268e151c562d6c2b3802b0e523a1403640a38012001c53f87ef1b46334445f85e117f2138c457838719ba231400c8a770df62a2c449894b122e2eec640891f19b233d43ca88cb0a9e1e043e787cd1c1238cc54380a3070a36dc67388d317fe1e6468886370956370c6d58a3f18b6235c62688e11c2a38ac5ad85670055028e3f7854f0bc229dc3c0839b074229fc36586fb1516224c4a589170f1e00dc051854f0f020e6c1d086cb058224fc3fa8229054e0a743e98bf5159e0214184896e81470e3418683090e5a29bc625406d968626fc74687091c4e38446fe8df30d6a230434187f1133a3abc321402b8012001c37d8a8b12963afc3f780190a9e178453b878107360e843658893122e22147748a871d36343c31c809901162404485837111221d7475b8ea516863a1451384b1096e218c1294007800e00ac53c8059157a1cdc22e8b690902120c40086fd0d4100ae0038a790012035c55e8019005629dc40480ad005629dc40480091516001c53c845d01ae2af402c8019179a19ac2d2806d149213042a78a7f014629e40f98b210e522af461381ab0a8a180430280c714f204f409f813b0a3e2a52063c42d089102b60c380ad001229dc4048a8714fe29e42608a8b1492061c2a7888d08ba2af402c8019164207cc1d080ed090a120424180a30e96200450f80c708920474196875b01420d8c32640ed94ee202453c8abd184e0c4c3f980c7065a062407481fa818f29dc4048a790dfa1f9440085a500022a9a056c54f08ba11e461387f309fa14042818a7f0452177c0ca84310266165c04e8be881472a2c4468a79090a120424187f1100222e45f9406d94f21174543847914fe02b4189880106122e9a015c00700122a2c53c8abd08ba016455f802b1492223439480c1089204c400c80690a9e05cc53f809f04f201b424284810fc21d2c3f8833d018e08a42e6825680db05cc53c80c1020e309c0eb85450a3218142da402b94f203045438479015a29fa003c009151604643e4800700da1214015801901ae29dc4048af5111a29243f880a30d7e264434288b9115a1c3c20b876a81470064015806d15ea03b42428009151622340038a490fe2179c6f987291d0a1f3c06b8a77101230cc0518a7f19ce11e474c82428233001c004806d090a2a2c524874a81db001c004806d090a00ac06b8a7710122f3453b86a91516223452487f111721a144c88cb681471d5c5b3843f07cd026e34c8bd880db00240038a7f0d0e339c0158bf709c622bc06b8a77101230cc52c8cd11dd22a2c00c8e09111a1ca45248e8500da08a43e4809b00122a2c06b8007005629dc03687c90f8e19a204dc7cf0a9e2b1c61387ff02f6141c6888609192e303464f852b14da1a2c255809b1d322d5c64080ed103a29244468e09144a28842f389c1043a028a076c7f10be619842d287410e421c7432f836f0bf227cc35a8df311761c3a051cdf313e5026e2a78a7f0bbe065427e84db086209ca036ca8b149222343a588b512d21a52015c00700122a2c00c810700da1214240848315ea268c53f802b000e00245458a49014500ae61d8781087a254c4cc839d07420e6c3f0872d056a0d4c042888d14921f4c3f882a101ce17343bb832d0102026c2bd87250176073447684890816254434286830c0a116c207827513220c340e38bf5005614fa051c009151601b4242874b0f921f1c334406d800e00245458a490012001c53f868719a222fc67388c71a22028c6d185270f9e006461d8c8107c60e1c66e8cf31a12324431b88cf087a153c3c0839d07ce26644a9806d1d320c4c0838ee91516382407687cd0e522ffc74284ab1b562f2446b88e1028208a475f85450c0a046421e85c901222be42bd83f70806187a08ccdf30232311c70a8e2b0a262404485837111221d7475b8ea5168615947138e1118b637f20a0c7cd1c1200240038a7f0d0e334445f8ce7118e34440518da30a4e1f3c00c8c3b1902))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc048844b059a00dc0078aef047a14d40958abb01661b4a169c26114f62a040038a7c835b06b454042cd94ee112c01b8792853b098453d829d1502006453e42b79492052453f429d85ce0a745028017000200541308a7b0b2215dc2c98a8115f6203c49c82d315f6005400b880f0b2220f4185829d140a27f444d826114f615dc2c185931502181c1608a7d05aa1fb439b8ac7059a245c46c888501420adc1f642d585aa2a04520844b14ed0b565408a4114ee02441f642d3932e1bec37f8b3914f2264416787f914fa065c53f82a710061be402c82bb151a2e4c57581fa859b29f42318ae9070a1a841ae8094858f29f415388030fce2a342068255122e0cb40fb8ae9075a187c53f42b784821c9214ec26114f616442bb8a8105ce0a74404829114ed0a7613082e7113616442bb85830b26181c2fe860315f60a4453e8a7b05ce00045408a770dde09cc50e8695053a0fb444282b712250a5600b8015101e0a5215bc34b05290a76049869f04820284392429592762dca139ca8114ee1bbc53d8a7d002e000400a87bf14161f2431a899114fe19843fa87a90f420b042e8883d061a0a540cb874d04e623641418ae8852b005400b85d1107a0c3419182fb14ee24ec543885710b60adc19382f513ce27a44f884690c221c444a5873505b211b42e942918122112c1f64289811216342e8428384f209ec14883b507720cb213ac18d04cb0cb42b783071561098657d824514f909762ac801b003a307212dcd0d156a06040b58ab0849b1fdc16086a08497203c4154249831220da121c2050485091619a8a448487062410041698aa205a2009c585002508fe04a8726842728a4109421f8bc60a0c1448a94843b17945d3421391362a7a041ca7d036a020a104c29f04ad080e15186cb06da05bc36041f182ea1b72004c009151507be48b88b111c507b653e80590d01078e10f87f6828729dc0468447028603d20ebca8316760fba03eca8301562cec03e41cd915e29f464b8c9f14d9071e039807907dd01f6055807d07dd06ce1098a7c835f001c5ab8a7a835b006453e41879516224c39d414d887210ba0a5ca7f0e5a1b2c287414793863ab20a0ca79013e329209fc08501d504f63f0824482670eb42b54119888628d2083cca9195629f450981ac81db20142e4808f054e20245ba40d794f60a9c0ba81e2818f10d454740ad84521efc63d40a3951629245e3409988c61e22041c20900a21a3a031c3bd1741001e19a800680330cd400340098bb61882003c0091516001c00c8485111a2dea00cc0091516001c00c888d08bd00660048a8b000e1efc00c803116a100ae4c88cf6803300643778a768033030c543800700122a2c53f8195111a2e044d9882119f22d5418486fb14f201642df8659013e07fc1ac400780122a2c00c8007112600ac53c805900c62af40418485090211e42418af5150e026453f8a791516224c57f80a3175229243c0856f0e961fc40b9827904520a5204cca77101224a468b81f3071a2c8453f83a10d960e745438a8b14f22af402c88930e52292418d874b0b9a08a404c8a7f02e6182c06b84c4813315bc04c8aed08a902662e68a77125229e43f2809d0b4a287c08f876b11860f5411f8452810700240038063013202b453b8a8b005629e402c88931252345c041854f19ce2c841d087cf071a2fdc53f8c0f1dd200643e687291d0a309c26f8e991c12031a06bc09f03fe06ba063cdb71b46334445f82c9115e0e1c66e88c50d0e33cc68488cb11a638cc6888c91148a18dc75f8c811b86247c6ec8bff11ae12ac4708dab0b16316c6268e151c562d6c5a189bf1d4a3a3448387091216389c1b88e11112237fc3ae8c9d1d6e304c62f88170eb2294a056c009000e00ac53c805900c62af404c8a7f014600642a7878107420e6c3948c271b463a143e68e0919a222fc60782c9115e0e1c66e88c51c663ba40568db70012001c0158a7900b2018c55e809914fe028c3e78da30e523a143e68e090dea1a1c66888bf181e0b24457838719ba23147198ee90032118c2ba83ab17762fe475f8c8114a6344448f868b0a4e336425588d319ea1e546d58c9118b618dc5e488d7189a238470a858b1c562d6c5a189bf1d1a1c247138e111bfe327464c8c12815b0e3455f83b309be02740b981891d3220dc62f84d31902339c6f98d11123e3afc293847c81472a2c5248a79112619dc49285e5167e0e3455f8b3500ee0c3405084b50d3d026653f8a87032a0024545802b14f2018c55e8059000e224c00c8099150e29fc189802b14f22af402c8019014629fc5438009151600ac53c8063157a0164003865d0bca0e3455f8309013e07fc2a786bc8147368c2a78c5d0f02339c0518a7f07360e84365854f0f9a3824543831300c600ac60782c914f200245458007112638cc77480190aea0e0c3c78d0f1042140c36d89790116057457f80df0fa63444578822907b22f2c6f98e851a3d028e1c68abf0612331a04cca77125218ec68b8ae903e60e342a78a4b0742123c61384d90db60274136408394ee2024449869d074d01b60b985030991018e0158a7900122a2c449801901861bbc37f870114ee018c242847915ea2a1c53f82bb175201dc52482290c6a1fc442a85cd11921ddc65740638dde29dc38086ff018600ac53c80091516224c00c854f14fe) (q (ReplayFast.packedGroup 6 0x258440e881b0e6e2b1c16986cd0a96067453b82d5056e022419681d704a60fe45d64273854e1be4128410f84f20cd45d88391061a05ac23188e3021e1b2a0cec33502f2024422583b103ae04dc1f6827d04f20a0c176832d00a200f41c880b1033a1c6211ec19d0721011e44d826114f616442bb85830b262a0430385fd0c062bec023805514f229fc53e815f003208f437c8c170122023c0448a7705aa0c541738272862b07fc57d8b6885fb0cd453e8a7f0582207440d86d70d9a18545d88a87061a268433842d5866a2a0453e80190df629fc4cb89611406207440d86cd056e0cb417689390652015c5d8813902d62c9211ec2fd14ee011c02a8a7914fa098453d8a810032181c53f889b0b2215dc2c185930bfa180c19a81d7047a1efc1298c95026e0a0c15782b308ce0c1402882d5072108f65408a7d0032305c40486fb14fe265c4b08a03103a206c16982b7062a221411e4315929618ea182c6cb02d60fe42328396847b1b3411e42b7866a29f40288b230c2a248c498869b150e190415b42fd950215dc1308a7b14fa00642c8844b07da0bca17dca810c0e226c5a542cd94fa047402c80790d4109d654086fb0f121cc44cb410d88c6104463f87890f8217d405a8971065901560868a770b260154048827514fa29fc15d8a6e84eb164c0868a7700aa004c2c885fd0c062bec2c68a7f04ee09e413e828303de0b9c14a427194ee0b9c1768aff065a16fc56641ef8ba229dc2258aff06522bbc01b81310b7e1c5c099c2ed070101560868047001f164c53b85771502226c60b80330d82003c13d8a7e80671efc4f1400f94fe163453b8091089615dc60b889b0b22164c54085fd0c06181c57d823100aa0fb417383290066003c13c853504a614ec3df8a1c80ab024419a844b144e2e1c50e86c1026e1f243e3827904fa0a0c5588055061a118c22c8c1103de1c5c5428703065901565588391009e015419683050651043654086ef04c229ec4048afb05fa15dc023889b0c0e09840868c170b22160c2c985fd0c062bec2c68a810dde29ec40888090fd61a8c16e8b6f0dde1f243d9833505820b74135819714fe0a0c13c827704e20b3444282fb156209d418384dd0e7e11645d687190e2e018409942fb9262248c3f58a0b05f60c3455842fb950e29ec404885b10ba26e44db89bd064e2a5c17d87a914fa199c574832085fb141c39b8b6885c72a041308a7b003229f216ec2c114fe282c050809f0ba20b8c2e88493031a0ca42b78ab100aa0c3416e839085c72a1c17188d908c607cc53e42e390aa18d41a8832905ce0c2a16ec46311b10b361608d1714fa07ce366856f16410436540826114f62024023889b0b2215dc2c981ad0c8a0b04169860704c229ec54088090c8a0b045208737113616442bb810d0e36011c166826114f62bec2bb889b008e2a04404864514821cdc60b85930b0607cc53f42cd859a29fa169cc17011e01f40eb825300f228a45bc8a1c859b15dc60b8a7d00b20a2644d86071502098453d88090c8a0b045208737021a24bc1448091012624c449188850dde29f42c185930f962a0440482cd05fa174c3368a8e859b0b0453e82cd064e1b345d8830d0dae2172166ca870c820ade16080b50dae15bc14ec6f110b507ce53e89fd05820d645378a9f056e01345d781770d95043653e86ef0c76244c231834b15b900ce11883f107da0ca40be832d006603f2038c38300e102fe54086ef10221a9c5b640b785762ea2059c2f3176d011e2c18593059a011c05980d31575011e08680b714ee0b3414e85910b06164c53f8cc5008e0b3405b82d303e5011e2c6832900aa02fc02385e5030205ac1c7404794ee163457f85930b2229fc662858314fe29f40f6837d03fe0ca44078047065907ce53f8a77012216442bb85830b262a042258703047a0aec53e410f80061a4a086c0b714ee024416985910aee075a05bc10f059a0a7408680b71502181c37782d31136164448b888514a20bca086c46314fe160c2c98a7d157a01641be82dd065a0cd40f940b7821e0b3414e8a7f016e181c44d85830b262bec001801b0b1a29f455e804d05ba118c589834b062a027c08682e2862b2ec4186831508a229f218aca8714922364471874d0d26216c4e3854f137a302205bca7d016e226c2c18afb0142027c04e858d065a0ca40c0818502d6100402984f90bf2118c1c740b780b22af42c1859305ea02da187c05905eb06040b5833507250b8e19481ff00950b7653e804d05ba027c08f8067066a2c8216eca7d03fe0cd458b42db8ba2302c194424d95021bbc4088a410f921eca120c0b3019e07ea09ccd050c75047602c8a81023a2afc08f80c314ee20244978a0316921e8c09c824c821f181c54086fb1136252c48b8885066a29fc16682d3053a16442bb85830b2629f415d837d0b1a0b6416d824101121c940ff8329021e011a16dc3ed05e50b66366823d065a0904176872514de0fd4050840111bd0b361308a7b150229e437d8a7f053a226c2c18593066a0b344048a7d05b20904044808f0e4a07fc2c680a10652015c34780cf0ade2ec41c8830d08c62364505896114dd0b6653c82cd1502181c37d889b0b2215dc4a589170e3508f60eb83ed02fa08f419642d5833a1192166ca7705a61644048857708960fb4179423d803601e405b40bf94ee) (ReplayFast.packedGroup 6 0x1ce160859304c229ec5408607002629e437d858314fa1b3403e888500e629fc44d8ab9129602c40078a09062203f400f805117620c3446c80a10d921c9434a8a77056903f60098a790c0e2a0437d8ab90162003c18882c10b26098453d858314fa1b34039856f1296001c53f889b0b2215dc57d832d05b203f453f8a8106a602244a186951322075c0be8a7719ee1b145c940fd85da0fd449c837505ea009c4b740bf932e283c007407d9502181c0098a790df6226c4a5891680e7098453d85910aee160c2c98a7d14fe09ec540872500f201cc00c81d68027004c53e40558abe21a41f080478f9a37d2009c26114f62a0400980191505004e1308a7b0b2215dc54080130dde29dc225809105e600641f6401384c229ec2c88577150202fc2258091021a163405f844b18ba098453d85910aee2a04009835306520b9c00c83ec802701f42c68013017e112c00785770b062bec023805500fa02fc225800f141e098453d85770b262a043c28b0d0fe60a9c5468793007a0c3c19640558be6221c54380b305e6153c02a8be5067200f407e410d80320fc203ec0bf011a098453d8a81003216442bb85830b26075c03e80790e4902fe53b804680ab153c57c837f07ce256c0c0818a808f181c2c8826114f6226c0078afb141e06b40238a811406153c3b185d10b19011e50783530d2a0c441798913110a250a009c89b04c229ec303801306a6011c02a80130b22021c1188a7e80ab29dc40887b2808f004c2c88a810dde29dc043823114fd004e2c6826114f62a0400c81371136098453d85910aee164c540860715f6043402a8a0f04ea04e40238afb0c0e180c2fe85830aee1644130889b026e043402a8a0f03322a0453d813904ea164c0cd880f00b2096c55e811d0d420684009404794ee186c377881115c2280c05f8abd0696043c02384bb0d79068617581c6833714d429c81ff0e6e0bac1f783ed099e06840cd84851535066e44281dd164201640d585b511f60b1c6494199950229ec09c827512ca258c4ad8b39150e2af40cc819b0a7207fc184821c8337203c10e825b0612004a0ccca7b157a09d45408a7715c2280c1a58b2106b6011a09cc0930122186a086c26114f62a040ce826114f6066409c857711361644303819b021a14e439b824d14ee0a440a7821c821b06642bb817904c229ec3b98593157a1da409b889b0c0e043413a810e833b024c048861a833715dc0bc826114f61dcc2c98abd0ed204dc44d860703fe043413a810f901e043a0ccc1790aee305a0c5ca87065a1b6c0c5413995021bfc3808887001d04de1308a7b15020064541800f0c0e2a041308a7b1136118c00c87890dfe1c042c885f3150e04dc19480530c0e2a0444d84630f121bfc38085f3150e07043e58a7e826f2a0c1758af082372cdc32a410d913616442bb85830b262a0430387c914fe0df415d8699101e016408686a0821f016435087470239011e54083ef07da0b344428c7f15561792009caff0652014c429400f808e05e444d826114f616442bb85830b262a0430385fd0c062bec60b877304e604e453c8335001e1bbc0098a81001e0cd409c8a7904c229ec44d85fd0c062bec147810f01260244044861b0b1a046c53f827704fa0cd468b8459110a1c5c25187190ec60b9c110411b964229f2087c60304c229ec023857702f2305c3b985fd051e2a040078335027229e42c9859115f604dc08d82e314fe17f42bb8603051e0cd409c8a790b22075c0cc826114f6011c2bb8179182e29fc13d8a0b0c0617f4147813914f21dbc44d804f021d0666365816b1561046e0d68a4103ae29f439b81f7164227b43b1401384a61b0412b808f0b1a046c53d8a8114161f240cc84631626004c4c88a7d06022cdc3924199833a29f208dca410c8a29f439b82c100b21e5c3b1811b016a1a841578bb108c61164158830d0e2e066c1ac82890332238c26e861c833b29fc19a82bb03e5004e54086ef0fea0b745b7400f827229e41308a7b008e15dc0bc8c170ee6164c53b800f01220ec409b8a7f0c0617f4147859314ee004c048859115f609f413d82790b1a09c414a81ee8273164c023817904c229ec54086070df629fc57d8a7d02be15dc60b877304e6226c2c885830bfa180c15b804702f229f41308a7b0aee305c3b985910b262a0400c8139011e01f40e487450e8e02ea09cc04702f229f457d826114f62a0400c83350f92282c2c986070df629fc2bb8c170ee61dbc3b4889b0b2217f4301819d008e05e453e826114f62a0400c833514fe15dc60b87730b22164c2fe860300ae08f4023817914fa015c1308a7b1502181c53f81c106a218d4008800d15f6006419a87c91416164c0af8577182e1dcc3b4889b0b22160c2fe860316da0a0c53e8a8100320cd4049809102720bcc048809315021bec3b7888505fa0fd428387910ba62ae44a587430e821cd418082ff0d26214418c885882731bec38781390f2205ea141c1d704a604dc13e827905060bd419682db13da0e4211eca770122112c1d8803703ae04dc17d827d050608f438c419d833a29dc1598093011225bc00082e706160cac4c886610fea174c4a5871d11b10ace53e826114f62a0400c83350c0e29fc44d85910aee164c2fe860303ae094c64a813705060abc1598467021e01640288304856f0cd400c8997162a))) (q (q (ReplayFast.packedGroup 6 0x2a0437d822900ee29f45408027000e2a0a03bca7b14c606d453b8929018e1cb41a8803903c2035c4ca863d00ee346453e407780ee2a1a063ca7b044608942e8822905d207c42478d19150d02a623c87da804f009c4498a810df602a44a584508153009c25182f30a9e29f411182250ba2089c5408229151e011405484850fc2061c1f2892b1182230c3198a7a81532a0418a800714f5009e25185c905e6153c53e8223044a17441138a810df608a40138485062a28e453d8237132e0b0416d8a7d004e121411484b1004e27fc4fc8223044a17442518485147208dc0638e331b4634443438a810df60c5453d8ce7192e0f4c11d8cd119ba33cc6848c910c6e002c46385270452265c0b982350a9e0bcc6138df50b923a141138ee9151e04741f3872707d606ac0c18b5f0806101c0548e090d06252c18188df0e561b2475f8c0d038a0b2453b83e9039a00dc06684ab01a214b42948639135a11b216dc2db090a12c216dc72705b60fac45282e10fae2a1c15581950155031e2e4854f018e10d4221802905b610a435b4027894629f41138229004e120451c823709620b6c0ab8ba10556028c5d7402795021bec11484af05e6153c53e8223044a1744113872d03fe0d441f28a771022188c411802712961142013c229132e0b0411182250ba22a3c013869a89632a042258a7714062da2257c4a30b92089c1148a7b129e028c54344ad94f6156410281e4839b07346738bfe8953153c30c44a596361e7a251c4a314fa088c11285d1044e2a0437d8229178e028c1558a87094a0c242468bae894b29f4112822304520f44160899714f63462251ca7d044608942e88a810df608a4242895b16662a1c5488a45175e29ec4cb82c1061208944ad8a8704460f421e5c4850a81014e53e81c100a60f2a18fc31f0d32245224ac023004a0cd42b78307156106ee0dd833f14551246544854f0f69123e2e685c90b722a0c44982e081c3097c34c80e08913001c540406581d20192241ca89101e19ca136c2270d81069603381830ea60692053c0a704d911f63d78b07020d06960d581a48007204c001828288ef29ec0da8b0288eb2d4c009446f8be6028a236ce9b188111ae15585ca869f0d3c3b043c589320f12234c2eb0db9119e2ac80410f6104ee612813b1845119617883af07d5117e54585b708f60022137c0a104dd1156523832c88a7001c0fa8a7a88a310d45a2444395060bcc2bd83ed012a0224220c7e115f109ae56d826a885708a4215443f94920d6458f882288671c24218ccb91c5110ae2cc882287b708a43df83da81c31e144c740db81b603841f6441d94f626443d0441395120d24530440f800e29ea206c3bd029905f60be818509890b8e2ed82e288170cec06343f7808a174a1f0c33f12550f6e15189ea83e717240f941b78fe61fdc53e82c100b2106439b81b714f50aae1558a4f150d0f663438a7e87ab0cd460d43d388ea32a41c383e31906320456c8caa819b030c0664159866a128a0aac15902a90b8e1718a8a829700540a5413b8e9204ea1e8c4c314f90a6e14d8a76835f06bc54440f781ee2a021e7cd0115110f361458c5487971f2c53e40b7816e29e21e3cb571511090e1218a7c81af202406b401392ba004a139c80304e503fe25480fe877333dc54043b5895e29f21d9ca4115010ec667f8a80875b33b45404191892a06421d3c7fb151107d619a81f4874b17b454543a38dde14ca0dcc1b915050e666148a88871f222c41f438b951619242ce437395162094597873a83930724540436f94362a2a043c3c3010d049e1a58126848b0914544431389060c4a1a3c34712910da658a8a80863b0d2418e435d850a2322141c2831c390d665c18a8a86730a141468a8b14921a32193c60715110c8e00f801b020d0c860128021020d0c6615d8aa112c10c560ba855d09a50c46544867315ae1512187c54f07cd0c162b28e271c521f346fa886486031cec242867284a7094c54142fd92b62e0a17dc4bd15010bd61b1881285c726cc5488b3310450b8659a8a8a85bb292447142db95060bcc34842d9836a0d2c33942d595020b4e4c884bc859b3acc774877e858f2a1c4188ad309e90ade00782b388fe26a2158c403164d0946044822504a10abe5d685c3076102ae055807904d90a5613c8205105d0a4613c81b0851f05d42e48b97185d07be13d81ee851311e419686db05e21712141ce1f0f1626d213eca790e6a0cbc363850c84eb06d453d427194f620243b587a084c32a0c179893284a70b9c1f6424f868a2e5211eca7908ba016437e42218c02213210ec12b10dd07de4d58b2b09e907ce047825283df023c12741d78ab20de208cc119150d0556175815505c101261008049083107262838b1d09dd071e56a81fa835b025464783f48343210c53f419b951217ac24683288333289c0c341819512153c23f8544827322944498a50826f2ddc1944087810e08c2093c30d071904762a78c0682330c1c309410f811e31ea086ce1711e2162c480890b06e222443ae8eb71d4a2d0c5ad80fd997a38b205fc5cd0b7a209203ec5a50ba6212c049811907d901ce05a85f5024e0cb200cc8f311ee2a5a009c84115e5003e1308a7b1502003c541801914f9003e540801314f21bec1308a7b017e003c5408607002629e437d834b1571003e0398a0f001d) (ReplayFast.packedGroup 6 0x16dc53c8a7d00b2226c17b847f0122021454180910b6e29f453c805911360bdc23f800f08b2104452d846505f2101c03982b90d7102160928abf026204bc096812b057e0a4c19681650a921192025ca8914fa29e402c81e1018e1bfc38085f311361bbc17b847f001e005452480c3167218d41aa8a9d01ca203c25c8989056e152c53d8a831a0603ec13681790ece1e6c26487f901220b040258aad04b624cc48d822d079e021407840fb9136003c53c83550972091c407847f056e29ec68183570f4a0d54407800f08fe0adc53d8d0306ae152c5418a7900b2226c17b81790ece132426380fb034e153416e85f9061a1bc405084cf033e11845ae80ff03ba166c55a40f18616046a025ca830122203c0ad859b0af207fc3608bc300962c1459880f114b509b61aa880f14fa29e402c82cf14fe065c15d80b7079a10641da832d03fe056c12d424790ee21fc48d40fb94f6226c45b840d01f6246c116887704e61cf207dca7b05ee221443f80fb0e7908761b08c5e83c3118c544847f001e00540f08001026e29f20f0ca8908fe0cd437f87010be6226c17b8a791492030c31a8a9d01ca26245db8a7d14fe016415d8068826f0cd40ff82e8818f1bfc38085f311360bdc544847f002a2924061854f066a1e041d0839b018e118c2b48a9d01ca26245db856b0659031e53c824705ee2a2419a854f0f020e8423f800f03c2226c37780150186221447e8377006e04dc17b899f14f6153c1bb847f11562a0c07d85b7018e263410e413785ba0c3442a8b3906aa04da123c2f715120cd42a7878107360e8423f800f11361c0437786ff002a292406183170aca08a43df863514fe0bfc2dc86cb00fe1ddc48d826d048e2d3c217843d02da16245778704862f292444d83170dfe1c042f982f708fe0b742fc88550c6a2a74072898908e62edc427832d0ac20d84238456b94fa02dc53f456994f208a43df863514fe00042dc86cb00fe1ddc1368b4f02da29a409045658a9e17cc17b847f153a039445989891506112c06341378652056c09b421d930e14ca063ca83176e30240638a2307d503ee54185b7054e200c37c821d08ca0fb407d859b1461152e4d4840e89730d3423f840d1352103c541448995060bcc1de823e8893261454f411b8892118c08d40e58b9a2e7c25c8a82810b16fc0728d0a802b1bec53c8015001a152c541888d14920d4c38085f3161632140428a7f0e2615f42a18a7b091229f22afca7900b20502244c4891511152e37d8a79010e29fa2a4c8851235150e00a800d190a04fa2a0c75919621e740fe42b985720afc2a4453f90ce2e320bfc17f098d14f616089968a77001c5414539806a0cb21e6ca7d04360f320e3ca7d032a143c15d8059038d0f3653e82bb139d0a361468631079914ce02180410f410e2e1c58a8a8a6315440da87da886337d443384308a5b1cdc30a452b8e6e14fa033c20d14f9017602e8067024114a64528a8a80132a2c2dc847b044e0022290c5bd0a3713b4007848b0b5114466248db710c110be21e842e890700041e7422d845a2a2454084831512164c2cc82d914f9120e53d800714f908b653e848314ee2a0c048822d0b26166c2cc857f069614441e7444388862a0a130ca830896098228cca8308863212288cbd504a5120e2c98599045208ac1168a7d15120734241450f94fa0164265450d950e0c2430944a59502001c53e4437950602243484061894a1e92016c061005a07ea110c5c7054a10dc11045018796066227fca770d5a186a27ec0590be9025e53b86ef012d13e60488706883b29ec142825f13ba199420e427f85e6153c23c80350c2e15bc60c412384fe29fa053ca7902460274053438b89160e2a27acdb70f9e234a221c44b0885093e242875082cb093c1a2845d00b205941c844ef94d6324225bca770dde12da276c5a315f61882275ca89074e2bec1224205840a29f2272c4850556161c1b744df90aa20ea17ac2f50505137653d866114c9006600c8e1c89b32a1c1838501058d135654183c31285134e4668db71b8510364ea840c899f01641c6444789c61b3a1f9ca83011a0fec22383f2899b2a242ac8762899729f40ca8aa28987327c64644c18122095465a8bd6897b256c05143e58b921dda19fc33f07c912ee5148a9104262a1a25cca49111a287225bcc2d14ed12d66798d0888fb1edc23e44b388962a0c4428893122d0e9e5448335074d12c644988f4895f12140cb84eb10b508160c48205040110fe21f8a8a89471c342ac825d19160cb223ac309174d07d60fa8a7a882b22743b8438b9516176c1c542db882a2a2a05fc001149218d465d82db150602fc5c982e585ca24e2236c32b0d3211d222ac56f02a61152221ca83012216f4129444195161f1c05143e9922a2cb448940cd890a028c06640198032387a1bdc9dd0ee62952181c7590f5e31bc0834215842a2a520b9c17309a10ba62a7854685c32a0c2e0840307d50a6e1bf844d05c103a61fb829a817303a405c820085c30dec022878110950b6e0ad8ba0847715bc08e42378be610fa0fac66b0f4107c629e8a8883c30cd453e81f51a0629ea0e6ca03150107162ac8335183d060e3b9841c81a3028c54340cd88f22a1a063ca8f0a9e00dc046844080ef0cd433c402b80562a02013c0271506224c251854f14fa088c11285d1044e)) (q (ReplayFast.packedGroup 6 0x7ec2b680dd0c2a06d453d8195000e15bc19a8a8307260e2c1838535065a00b41bc410d9516122c30382da81fb2a24086800714f603f42b087bf15161ef43dd842f05670d1430382b2821b2a0c07e856114fe1efc5458a890f7a1eec217857e81fb158454480fd000e29ec3df84eb151503f63e78da30ac234441f78131192e327c2388419192236dc5f88df519922a0c086817d06ae326c160805b151229fc3f187bf1dd62a2c67387eb100a382427582cb01fa38cc2bf40fd9c2a23c42758c81199a29ec75f8df515060cd474c8a870262327c238847f0a9e0bcc5a881c10af20c0c677856b18c237f407e8e1116b6159c23787091c4e10c470e8e1f0f160bd44098c9d0802041c00e830f0eca304c21d844b0b09043654483350ac234443df8a8b08fe06bc2a78a8b08fe3a143e783ef192e04c464f847102fa10646488da306ae36dc5f88c9b0582016c53f87e3066a3a645438eeb19ce2a0c6fa84890b6e33247198e0901663afc2c88b51021a29ec64081c11bfa33342bc8c6106061686677856a80cb29e440080650651166e6fa8cc887a732241e9423d868a08f21b5c0c30fe5085610a836b00310c0e181826117ed10162cd881287fb335c2be435d9b560d72181cc7906060afa10ace1d1c3e0bd420283fd0429167e54182f30b120474187809516c515d663c85748b3b1004083459b8f5a0062204ccd90811158654481cd151215845b443ef981e1cbc606435d86ba0fba2ccc76d00e5164e5448b7f148912de3e78cca87c3010402284b682d30bcc1f081688b232a2423f83c684c7098c123458d8fb23afc327458995060bcc2db83f48ae3257c2b844b595060bcc2db83ec806700cc54140f394fe1b2c53740ef81de03cc3e942678db612d20fcc267050a07e22c3c1c114f9017637e805c8b0b2fdc33e458394fe339c3438af68aff181c629457d8f9e33222bbc687079115d6677856b8d0e2f7a17eccd105f915a621887088acb0bcc1c040d1890a11e4068456188fe03322a6c0230042006c153880310120db453b454b8eb2041a18bcdab062d00ee0da803a8a931b945a64489950616dc21a84888a7f154461e44318a7e10c2295ca89158e2bec295453194fe313c0d04521838629f228aca7b036a15644ac45018dc6259c53e44fd999a31da1ebce1d05060f5c13cc27917d9043e13d810e827f033c09f43ef87de36dc6df44f1823601fa277c2c9182902f653c809f00b216fc05e865689db1bec55c44e38a9e04741bc8885194105a619487e102d1046e1cd811a89bf252c269c451023913260bc87730b6e305a25eca7b13ba07d2145c73709950a1e143828b0f9203da25cc2c10a0d12d623c8c2681af202453d855101ad12ce15382a30e1d017e49a805f0659079624283c680bf017c0f242b98572311464b84468907145424144ab8baa1764526432792b60c9c545423d94f2117453c8a7d047a2c6217eccb317be0bf4208c6870821043670a88f10b1603f4708810d16b63ab4757846f138e120e38480031c4d11ce53c8c0d14b21dd2238cc8d14760a4a237ca7318cd119663b8a3b05911126246830909e110be34c80be881f2a24122840e830729ec4ee818283f31b9c40481f888571ee439944218af2105220cc2e914d510562ed82270a41060e33281828823339463b440d94fe339c343840999de33a2149c293188a325c6664067857e31e40338c8082b722fc0ad417d80160ba44628a6b02f9101e2808a8a837b04c40de43ef9bb6311a1e9cddb18990f3e6ed88d6870f2064269435d903237121abc63709a50c5e31b8dc485ff341c3cc42fd9a0e12aa17cc3d319b90bc61c38cdc85d30e1c66f400b870e002a167ca530f190b265298816857f294c66d42b989c61dea15bc4e3115d0a4e164877a84ff0cd413f415582ae055211bc23715150a362378a8a8297006c0a542758a622a22139c4fd14f902a60548a8884db0bf4545425b897a2a2a0ccc1991515038621e84b280ef01dc54440c984ce0382042c0c90109091e2768a8a845b252c20a41e1890a10aa0d3cd191511067e5a98b4a802721ac44c8012830729ec401818282b723140ad417d992210820adc4ef084104c616488ae82572a0c2bd826081ff344429380ff192e0f4a092ca7f19ce1a1c25a411b85de1e0207fcce714fe002c34388c681f716fc08040f187a633440058cdd118901860308a7a81cb2a1c23c84d8819f17342dc836e818f001c13a405d80ba0cb205fc92f0dde0fa2042c3bf0dd101ce5848a7a80cb29e422e855e802b00543778a768097153c5db8b0e80670bc40be83ee802b1bec544847f001e005452480c314f2012c0398a7d00b20adc2a58a7b1506340c2db86ff0e02226c2f980850f8e0194019866f0ed211240488a7f032e09b43d387a5044e0aec15380430eee106455480bf03fd019600a8a89001e11fc02580c300e629f42a58a830dfe1c042f980850f8e226c2db82b714f6340c53c805914920194544800f002a012c039847f14fa152c54181790b6e305a032c2cf14fe065c15d80b703f6106406381ff02b60c2c12d811b0b7e019406784c8818f152c0ff82eb150502163808b3909be0d2c2418b3880e71c041a5880f051a1022025ca89002a292406186ff0e02226c2f980c703c229f4025800110aa21ac5c788a706ba07fc16e80a11506) (ReplayFast.packedGroup 6 0x65c55682fb10da0fa2118c231142a1d740e7830106e10e6651d84c286d3073c1b8434f868628ba120c21f1c22162c110834e816b1b6c19680b5048214d43154327864e0faa07ac293147603d2193c079064e23521a7c90116b631b20a7ca831512053c53f432785821fe218ecdfd057d0c460f189cb06e226ec0e743018aa60b86482824b0c723a6216cc7390eba3a3450a42d39d1a08c2167c73706d10afe10f8e110b16084c4808b5b040a3004158c3711d6e0a02143c9011802081475b850905031d740fb404394f6204c021859884e71aec714856284d729cc481425f94e63a9a125cb43120508c65a18ea68443385c716421f9c2a23ba109ce151c59082e45f88c68017002c4624207917e2312102cee9121507e6774889483ef3ba444841e39dd6242a0e9ceeb1129073e77588908393118c16087c480bf017c53d41c38dee2a2a053c0a714fd02a60548a8881a311fc068418384be060a0decbeb1501052e1438a80801b00340a5419f83922a020cdc1f914ed053e2bf8a8a829b09ac53f414388922a1a084c109059d04ce2ab822082130ae415f402b80562a2207ac1bd191903361608cbe8173194447340ab8aba1592021c8130f561012015c043019a181c54587bf14520dcc2428245008603343038a8b0f7e28a41b98327090a29fc543819512c6259453d80ab0de600ac1dc80310a7a228c29680490fae122402b82ab0292112405c832d0e5a32fa055c00714fe29e415d804301822a0c06686071516024421c87bf14520dcc1938a87032a12142148423015612ec0fb8cf100d60522066c0cd000e0e9c53d40cd819a010c5418a7f0426314a066c043150603d4543848b0c96033207ac45300860e64021810914f62a2c19d80f514f2340c1dc410980862a0c1de843d012212d207ac0f5026604241a280428267010c099834f14fe0aec0608143092e12641e286d9013e08c41a2845d00b2169c357414382660c441a28042826703d40038a7a82132a2c44687bf147a13f418040f580862a0c07a8a870212084c5454109877a053207aca83008603d408483bf18ba066c26b41099506053402140f5808607040df857b029902ae545889b09f901a61cd8132808701a453c80ab008602c42758a8a8193032416a4069951229fc15d8043015606d40348043036a29fc15d80ab0212084c0098a8b010e020c102831d03da09cc407824b0db215e4105820705ca0cb42df808d013a065c0cf886d05b21af45f786030bfa03d440281e30756053c158821e81eb073c0e9808d01ea050c2d0844e833f02fc1f481b5124a221407a85470c0617f40a783f080d32a0c44489250fde071c02c820503da2a1c394806906961642034c3e91236030c231855f101e01a20cbc6fb01862ea20a7c45907e6053c26740f583a6073c07a4121961a0b4a084c04314fe071c54340559c12015204cc56f149a0234170406988c601a2021c0ab076e29ec05588030ee61074084801308e229ec40180ab0ee61074084801317de29fc18c8a89000e2a0c02c808703da203c02181c30f06067c5a98b390f12118c55f809d1631010e53d8a89000e2a0c53f808703da203c02c880301561dcc20e810900262fbc18c89dd00e61e841b583b500860a0436c857906520b942df8197033e2d4c59c8099024111c653c86fb1696227416a43b79516084c44d80b114fe2a1c27e850f14f1065e02c83b506d615c40cb83cd06d20e9605b832c821329ec5448007150602ac4018773083a29fc0848a79033e1e0c3dd8368850301640e0834910650426543805303da021c08440ab81562a2208cca7f032a0eda084ca87127a143419440ab88e22a1c08480ab09d60462055ca8b0f7e28a444d8a7f019a13f40ca8a9105760524244806b14fe02ac0ae411994fe29ec2388a8709160424003850d1506021c0ff850e80d72a94035832c821311c45438a790df613dc2758471150e122c53c8a7b14fe1e1c08c8b6914fe176c0ca80071506124c2258803066a1bec0e08737037e07fc11783b90af20e9428d86030bfa14d428385ad058232fc2b6828102122b4227bca8b0f7e28a444d8a7f019a00c41718195048a13dc2448a7b0a7a012405c832d004e32fa0e4c6fb103a0722238c213151613ac23845a18806087a238c47104262a2c2d08afb16a1168603b847194f6001c0e08a8304262a2c0df857904c1025e53b8929012d0cfe179833e809b013441b40a98a9e02a216dc2b7193e11c43ba82db0b410a06140856e88df1ebc3db846e8b0b251449089148aeb30943ad8c228ad71f3c62c412399fa048c67d4561804a008c50c45198036007450c44fd95122a2c51487bf00621cec31389651671122654387d708f20aac5aa4275951211e413a447193020ae2237cbb9020d10c6541822b0af214621f8ca83164e16cc49a808d08060fc220cc321194d05361a2814c880329ec64087af09f90e2e64f8470860f1efc545430399ce15d453f42db857e28ec63c40fd8262106407e820d19020afc20642cb85962a2c54487bf039a2a2c3df80cd16a1084e3df821285972a2419a84eb14f60b2c295854e85971bbc06e81c88493092419640fd98f2103206ec05b0582158411487bf0f761ef453f8a8901fa299c30a81c1021a037434c80be81bb016c160856104521efc53f8a8901fa2a2c2ed8195197e)))) (q (q (ReplayFast.packedGroup 6 0x17653e8a7f15020c4c2a7833514f20aec02c8a7b000e2a0c17985c900ba0704037845d086a0cf40b2857b0722120404a83a10a7101be6db8a7d14ee2fdc15b8cd1056229fc67382f1024a2a0453d80071bea303c640829319b21034677868700ba34445ef83fd0e6e14bc27a8651066a017c75f8e99150e3a14719806f060e29ea037cc611bfa03247568eaf138a271c291847d03fa142c2c18c9d0535017e007818080bb29f453f8a8114f6001c54185c905e60c4c2a7833514f20aec02c8b690902040c02f845d02ca200402e839080bf29f453c805914fe0aec2a78a7717ee0adc66882b119ce0bc40928a8114f6001c54182f30b92040c03b800f16d237d46078c8105263364206852f09ea194467788091d7e0cd43e786871d322a1c6db8e851c661bbc02f833514f20aec02c8a770bca2d24661839080bf368c5f88cc900be118c7048a4911360784228823f061e10ec10e850b08ca0b3415f405f9b46303c1498cd919de0cd453c82bb00b236dc5fb8a77072217ec2b7813b0f16142c2328d11104e304c630828a806729fc54483130aa205d453c82bb00b22a0c6fa85c908d203541a4880f0e5a050404f808900de07cc13c811f0066017a06acce719a2303c641829319b233bc6db82b705e204942068bf10afa29fc3438bdf1b5636fc15888cb06ae08dc54485511d7e083453c82bb00b20e442fd8c6304921e2c3ac850b08ca160c06a828b9bfa0a2a147ca7d000e186c5418093051e07442fa430794ee1bbc0a58811085d0c0654480d104890a2e74288e70b163a642b5828a83d307a454c42ff85e6153c19a811d02b215bc28f8ac085f72ba42fd87dc85cb2a2419a818080632a2c7428a891d7e181c0188e3317b90b66446835885ab2a0c1798435062a04bc3f042cd904e2832158c2f1001508fe2a7833505de0e6c1bf4029950610d420582f30b92153c51c87db047e05b4014857a80573a645438e8507fa00aa0f4c2a7101207a201fc3a1007d07e6331887d071e18d2038cead1d6e07e475f8070853737d474280c91d5e271c292800311ce162c145ce850b9e219c07ccb5b0e7230047468905142a03e20aacdab139636fc5ad8c8918fa0552140ce99150e3a1470e8e1f0f161f3447c85051bea0c72128c435025d08be1798ead1d5e08bc29289c5138e0ab4197873506c215bc14d416982ea17240b48a8f03be094210ec21d045d09a63e78c58807f00fc055415591ce1ce42c5815484c72b4c298425f8b063272125cbf708e629da120c5c9129d08de3e78c9a846333a420882fe82ab3a340aa422f9d5a141424e81f384f607ca090ceb702410856747825e833f1dd42c1418b996215d417a41738db605ca0aac25f010f09ac043414f849624143618e9a828f07f416441378c7215ca097ca83077e10da090c24b059904161d08c1881fb0d8c0aa40f9840a01c2046cca91956038c08382170119036e07c881f156d03361cc82b8816b130c1e4409998ee152c232408d87f20ffc54a407395060bcc2258098808715ac4324015802a2a2419a8043151200540038a7b066a1642021c4a1090a06ba018ce850461005600a8a8901a211fc183402b9bfa09047568eaf0a4a087c2c58e1104422d6c60089050482078c7578371138e073c00182d8802b005453d8a89036a2d4200ac0430f7e00540688a88802b005402187bf10060b3c5a8401580861efc44d8803150600ac00a803112aa2a2406883350a9e046c53c8a8305e6112c01a8af9158e16fc046836b064d00c6543802b15060054179844b14f2010c3df889b10062a240688a7f0632065419a84d9036e0c3c0cb827f08d6062a00ac04300e61efc54480d1161a00540188b50802b226c37f801480e72a2402187bf01a229fc5418b510056200c53c87bf01a20164543828b06320dac5d484d9032a20dc58681b70dfe01cc0ff80bd019a007405a4073950e0654000830906560b1c3b386db079a01ca066c7bf100629e402c8a8705160dac06884d90632157c05e809f08c211645b2850311aa175c163812f07121c5200ac015046d032670482be810f0814158407185020dc202dc21f10ca144c66a82868087200c541802b151616dc544847f00e21bec021844b0a9e02cc19f8a7f066a14ac2cf8af907860f042bc8137045e063c28385810199010e038894b0df62a240a78e3300562a0c54588031bea3a1453f808701b6180c2fe87891a22339c44f889d1132325c09082d51322032411487bb10da1bb40828507033e36dc02d83ef08be0c7c2c28bf910361c7c0988e091d3224b40a38c250eea03d416d817d01fa0ff41c38651043e162c4808215036a010c75f8310842b1a3c10a89cb16b6300475b81d306e2073c75f875c81b729fc5448071029e2a0c323889f1695021e4a586fb150e1e2444f889d1132117c114812080e32a2c0158a8908fe2a0c2db8071089602cc19a859f07860f040ff8b5080e32a2c544807108fe2da2038c02b15062a2c5448a7914fe021c15d847f029e16dc0e081bf0a4207fc2bc8c35101e0004175853505ca00d417d8a890a42200c0da802b15062a2c53c8a7f010e07fc175847f0b6e07040df8c350a6a131c0bc8073006a15e440782e50b7e250415d80590436098c1148247079a09a432c8abf01b601c2131c52114f20dac32c83cd04d2098a17dc32d011a) (q (ReplayFast.packedGroup 6 0x1a1c01f407586820f42037cc8117ee29dc2008146807f0264609402b8a420ec2014c2b719a20bc464082b914d6336453d806f19d211bc3ac8108801300a40158a8b08f629f4004840f150100ae53e8029005609d453e802b150200a40048a770dde2b8c1a581a6805729ec5408a7d0012001c5444009805200245418a7d005600a401f4009805229f40048051074201b454182f300ea10d4097808e80eb00a4541824114f629f40048a7700ea1cdc1d0801d00362a2419a81cd1502052c22a87c70dde118c44d842f09a501d601f802880db0c241988392807f2a2423c8b6880572a2c54481910382108453f400980da00a4541803f14fa29dc372807b15162a240158075001229fa03dc02915060bcc02d8a8880db00a454182f314fa01b41a08435025e023a036ca7714fa00a4541803f150201ec3c580231c66090453d8bf7056e33441788c81057229ac66c87cf1bea18e46db8e8515123afc43a8479066a153c0078d1116d22b1c0ad8c9119ce07340bd88d319de08a4328810301e6382406a806c811f2a240ff80a880db368c036407b85e6016c544406d87fa055202fc08f0532100c05d403f950600a453e8a7705e629e42e48abd007d016e2a78266807f2a2423c854f092a01b45b4875f039a08a453f826306f900ce36d84fb065900ae0c8847b082611ec0e18579069d00a653e803f00b600a45438a7d00562a2c03d833303ca00fc53f817514922234067874b0452035c2ae803304ae1b2c02f81e7151101c65fb82b7192e033202dca8900b61452019ca8700562a2c014817514fa01ec19981e5150229dc01986e3007e29243a5888d019e29fc2ae822901ae0a9402f86cb015602b404982a717ee0adc66882f1024a0ac46888c910a5e13d43438ce705b21f343e78e991b6e3a1454483a7048a016c64182b919b233bc5ef8cd7193601c42ae82f3086a230446184b303f20f52038cdf307fa239c6308dfd0b9e144c7048e1119c20f8420b8c0106ee241424d8070815708a453b893703f22ed202fc2ef00be131201fca7d005201ec01f8a7e80bf0ccc01280230a2e147402f845708b62a5201fca83066610d401f855d0b9205d417984c515120e9c16a813300ae00e40dd80ab084e0e7c1ce839b012a0fd412481dd12a101ee0198a770bc200ac014855d02ea00cc5438a7715060bcc2e48315098a17241798a8b0dca157452480b31572226c4a5834b03c2114453f892b15be2a2406587e0805329ec014805b894a2a22014cc8117ee29ec53b802b0066325c2238db71bea334415c8cd9056e0bc4535840d19ce33bc53f86871a222f7c1fe80e3056214bc27a86511d322a1c53e8a830b920bcc21a812f151229fc704854f1d7e2a2c5248a8110121b8c6888df506663a140148a810dc6204406a80c90d7e052a014c029004e08fc08e84810fc208bc1ce81ff00ae016c34784290c0a180404a81ad041e0bfa02dca7f0d0e2f7c6308dfd1c22088410f851319a20a1c02d8ce1193a1e2c03d40e3806629dc2f0802b00662fdc15b8cd105e2320415c8a6b05623364206852f09ea339c6778a7f0d0e36dc6fa86511a222f7c1fe8ebf1bea2a2c71980b318c2382407140f999a23204084810281c73a1410f858b1d320a046fe89cb1c2203e2059c0b1150100ae53e84eb14fa29ec0158a81000e2a22015ca891a2233445fb8c810572336453b8a7b1502339c6778a7f0d0e2f7c6fa87cf1b6e0adc178815b11a619445358c911c120b9419a854f001e181c57d8ac7037a38cc6fa8a83006636dc53e8bf7056e33441788a771d7e02cc0158c0d18c21c8c497863e811b2a0c6548cab01c6023410b81a90b11040e1ec8bde81af09dc10440d58dc6152453f88111506172420b819d0192252c44d842908460fb41a9822d17b20bac09e8057024d032e0448c7a8193252c44d809a80f7041c2c1406599a2303c032403380f600cc5458bfa80f700cc5458a7d019201ec19a8a8880f729dc5408a7d006601ec23186ef07562a0c6fa8e09181e2fdc15b8cd105e202ca064c4eb14f502ce4048d1115161f3c71985b91b6e2a2475f84eb0a9e11fc60b8c81158e05e41498cd914d6056c53f8ce7081a234c3438cef0ca22f7c0158c6103ea21ec05f406f99a201ba03dc07b066a2a2203dca7d00662a2c540807b0b7229e402c8a8908fe2c842fe8603081e0e7c1ce8a83026a02cc2b7407b80660b94545406f996608c2032c29319b233bc0918bde80bf0cb402f8a10806700cc544405f8ade0cb40bb839680bb1bc446c403394fa29fc189833514f201740da84cd0902019453e805d036a0cd4266848114ee29fc54081750a9e29e415d80590dde01bc064803308c612c4541830111360bcc2e4822908a2040c0f9823a806729f453f8a7717ee2a0402e81b5066a1334240806f0192368c0ba854f105a1bbc71981e500be29e415d80590bf609243658d11013a1f9406a8033023e37cc494807b0b920c9405688c3030d01960658064819305d42a781b5105a29dc377833514f20aec02c892f0bca0e442fd835f06b60d9412480d7095a02743f2811f109630c443e813915c101be53e81b50a9e0cd453c82bb00b229dc003828f150607140b482f30b921134081806f1136345a037c007150617240da81750a9e0cd453c8059072217ec2b786cb011e07bc05681d103d1) (ReplayFast.packedGroup 6 0x69a033ca7714f2252c13e4031839a0b9200cc019039a13ac53e4019951229ec00c8a83000e29f200cca7b151200640038a7c803329fc5fb8c81192e111c5448a7d1bea073403786071c66344457d86030bfa003c15b82b905d229ec53b86ef100a0cd43e7802d00622fdc6408c97088e2a2453e81cd00de181c7198d1115f6003c15b82b905d2002c53d8a770dde201419a87cf005a1b0c0338da30a4e153c5a882f30a56259c0e081bf19ce29ac2838c3f0f7615e4648845f06ae382474c81690152276c4eb8db717e233240578bf7056e0ba45358c9119ce29dc4028a89066a1f3c52c881d103600640ad82db181a1f5439180e8815f29e4607813b02b6281c3c5818b18e605342378e1116b61de42b38c9d01a902a66d18bf71902325c22382b9056e0ba45358c910016149c1ab816914f62a240e683350a5613247198a770dde20143e787a114ae0b44138804516a611441bc8db712960e8453c813b05ea056a018ce850a9e2d4417985b70a5630244b381c1006a339c535817d017e30fc057859f1922368c071845f06ae382474c8db702d22fc42c58cc9006222143dd8a7b14ee1bbc4a5845116a61f540cd403194f2303c09d80a9140e31cc0a68e1116b600c4600878b05c214142378779022d01be0e682e480cf29ec53b80d70f0629ec016806f00cd07365408a8b0f7e00b45248bc714fa2a240168a77090a25ac4b48b3d16d1055653d82a30082264a0a0c13902aa05020a7ca81002a29f209ec7cf01e502fe54080bf075a21b43e140d581aa24140a7813c82b70d740ad40af87be02bc2bc415b940e272c6398b5b1c221ce40ad414f825e060c0a741c79502005453e415b8ace328c135812f029f04e40e78370827b056c6008ead029e04f20e1cc750f9e31ca071c0e3151506760ce8a88837704b401e83a11721035606a8ca2822f053462c8b5b018e30047088139008e27d408b8eb30b1a0dc2033c06708d906b62548a88835330346408ccd0802303453c8c77083201aa05acc8107c629ec4e5814d1c3a387c3c58a0711f211bc05a41a795120cd453b83610d5a15bc271419d88fe07c2093c127032105ee639817b182504ee6078c9717ee32042238a7b027629f20c8cca3120a048c1b881f7030f04e40a089f5030704dc742417b8ac2146414b40ab9c1202aa0a6c9cb01961f340a640ab8156032c708830482f3121c19b8579155d02a63ac8cb101523192002cc9717ee3204223800514f905de53b843506661daa0b4c109139a0d7470e8e1f0f161674181413b99ce29fc5fb80cd14ee0c0c09d82da81931f3406441558c723a644fa402d950e00b453f8a890916055453e841507860f040ff83350ec6153a0adcc01120a04bc1b881cf0272050475789d3090627d209ec139027a0da20aaca8115062a1c0168a890916103c53e414d9bea31ca0a5c9f50281042e704810a8293118c17d40cd856e033453e414794fa04c41c541419d72243209eceb703a504e675b890c825f3afc0f141239d7e081208bcebf111d045664d821e82170f3c10f41098ca2087a079cc9b11c103261e788e6818f14446ff40ab991237fa04cc2a70fe5021e11f82b480a7014c097407b80f62a2a035c46514f9019e1428182801b008c00640538132019a016ca8b005a04f40048a8114ee1bbc53f868700a629e45a685e11bea2fdc15b8cd105e204941588da311962964606809919b210341ab865119ce02b4677882706ba03247198e9b1d7e31846fe80cb010e035464e8d111825014e09e8009150229fc53b86ef1516226c5438a8914fa014c0ca82bb00d604f45fb82b719a20bc40048a81005a04941588a7d192e033466c840d0a5e339c6778ebf151229fc3438a770dde2a2c44d8e331d362a1c3e387c90f6636dc24a84f51b461f3c28781c717e2031c6408d11193637d42238bdf01e631840918109015631da035c2e312ce0534265809f022a045c0858b7f00d5048e0648df51d7e29fc3438e9b104e31846fe80cb010e035464e8d11182500b60168a83150229f40918a7b000e2a22091ca7d150e09d2016c02d151104260648dfd0196021c39c8e091c21029e704827280d70aec5438195014e2d54035814880eb077c0ed8c02805b2a1c052833b086a04f45408a7714fa0bcc23c854f14fe03940848195062629e403a8a7d14ee0e8428a8381158e05ec01640758d96048c052810914f229f4189854f08f20cec53b8007158e023c0bd8074824729ec1488123065a08a411280ed027201d209eca7d15122a2c54087bf0a9e2a1c23c8a8914ee073419a876282070d2c19d84ec81eb2a2c450896306dd02961738102813303d453e406f94ee2054335892f014900160378005013104ee19087af0a8104e615d8b9912c102b664b8a7d14ee29e452c80ac825f0bf410680f8824f09d474c4087810e04da026c01f009902ee0c480ba824705d414881f30511047e5458a4912b6289c446836e821329f415d808503da0f42081c3bb15e103ce3e78cc8810f2d6c2b38ca3010d011e39c804701a9038e2d685d5048d029653b86a70149035e1bd8a7a81ab219c21940cb997a0882064ce09043d02ee0b782948087010c66a40b394f2252c4d740ad97ee3034125846481571e2c083404d80360132054c5170659023e54182f304a101ee3e488a3104500fe6688a7f19ce))) (q (q (ReplayFast.packedGroup 6 0x6bc540417b86ae0c5c079406b9c1201aa0b6ce1116b6159c39c806681930324084412b99a229fc6738687025503561f5816d0d822cc426840819b6e013a035c7cf0299019e6518905030e003a027cda3096d00460418009002229ec0338a8908fe0352008ca8915020044541800714f900465408a890022001c53e401180120984027858f0021013e1e183c1151211fc008822b190a161c5b540118012020c04880110fa62a242dc8080806f0ea4027845907210046004803700222a0454482a314f6001c53e403780122a2423f85b90a9e2acc15082a900d62a0c130844b14720bcc60483c302da0fac19485d103ba161c01b8381034606ac54a8603033901ae00482a315022a2453d800714f9014e668806b00a6281c0bd81c28237153c08d41419d0a0b4c1708141001d07362b78ae881e7382407940eb82ea0a8c5cb80ea8393024417981051841060e53180088297281c6398e110e721bac651815b120a060c0a5800e822b0f4c0a640f381e604543e6859a838f002c71941099bea3824084416794fe339c2bb412b91a204aa0a9c3a102a5055604885c9178612fc27840a7821a029a095cd1117bd04864a9812a818f0cd40048ac90896021c07740479b4632740638e1104262d6c6008121008e27d2097c34308e9048e53d82a302ce2d0206aca7b02aa14fa00bc44517b60dfa008c011002e0352007c00f025e048a0c9c193094506fe2718a8881b7036c53b403f802a00fa0dcc27f0011028600e80a080a7014c53e417d8b72123c545406580320192062c0c5088103ee07d833882c70cd4544403180622a220afc01502c6057c58085cd02f906c61538532815b02b4016400f801e0dc20d3c057121d03c664b8a7d002a03c20d2cc9714fa005466882f88327071c00c418d803233445fb82b705e1062e01686c30011003e0fb800f039d056e007815a81c7003c071412f801e04ba081c103151506062a48a8a82ff0f6c545417d89ca2a2a0b4c89b1515059644d8a8a81c30384545414f83c22a2a09fc2dd151504ee1268a8a826719a45454127801e30d208fcc37151504665e08a8a816302c4545410d8bca2a2a085c685151504063148a8a81f725a454540e98f922a2a072c95b151503760078620818b25ac54540b98f8e2a2a056c11f0011003e0078a8881572bfc07d40a784ca028600d801f0e7d026e5748c310391017602c80a1013a15bc574805c8077112c151803a801f003c19a84908107053c00c40819506112c19a847f0a9e0bcc604810516620faa013c027044e2a2c44d822904b62a1c1718195005a0894111814318ba0ca2013c2271516226c114825b150e0b8c0ca8225044629e437d894b004e1e240058a7b0a7a01fe543814307a101c631a8a8a8017002c53e403b821e128a006c2290319002e53f800b045203441118225069a0f1a005c00b002a0a8c1a2834700762a1c0c9810d1136020c00d80210046022c521836d0b9a003400580150036008c151802106da17345438193068e04340ca8345084a108c20f824f01022f84038400d801a2a1c2ef81950326002c1a38345054606d41948b7f02860c242eb8be1058e0e5c1e5824f03b2155c216841700fd020e01d8a87010600ec072408381061b2c19681b0801b03140408429049e2f84006407f834a0402038c143065100ee0058347068a00ec03f80e9078d00ee0058015054600ec038800b008210f42ac83450546026c0348a8309d6047a04dc1b5126a07ac0b78083065901fe2e682b300eb02e4545407180360084011836c8077002c00a82a301ba05d42a8803b00fd002e53b8bf7005a006400482b70676156466882f1001600c4545895b1492226c53e820d036a2a04377811f04b61104054836f150637d453f8ce7024a08a42e68133086a1a1c0878d11192214bc3e78db709ea01c419d845d02ca2c8402c82bb07420922038ca79181a29644a5809b00e2368c12e8c8b094623445f886cb065a24d414f8acb17be15f40c48a07021631cc0658c97015a08043478c1305820af464e842b0156219c137856703aa29340eb812700ea029a018c6070061029e64180a6822f009c54540dd81ca045c07480dd0011045e54081170b922a0c1a281af14f9045e2a8817502fe277a074c009090a11fc3f08a8b044a292444d843f027d03761a38a7c81af0cd452e40d5950615e422140bf91362a2a05cc89b04d902ce54182ed075e0fd2057c7cf18e502a654588a90f92208a037ca7f0d0e339c668813105e204940374015802a006204bcda30f9e03fc469406f85261022033c5b90a85002600c80088097024415485c704a9005600a8a8080632a2419d818080332a040188a7700321ab41b081cd15120cd454188eb1252222404b883903721b5402285cd05ee220c23f804a8063073401884eb14f900c653f801914fa02a45448a77100a1bbc0e6803115f629ec27f806f00ce124c0f682bb02320f42033c02d0d8629dc377801905860ab41628a7d0596019c74c8a89039a00c457d840f1bea29ec27f8da3015e2a2400c84ff14ee1ab43778805066a1d042ca83f7110a2a3a057c2c3055a204c5448d1117ee0adc64082b905d2002c2938a6b19220d5c3e78db717e2332405c86071c66003c09d8e0902b502a616282ad058629dc37780b301ba019a037c1cd1512153c17985b7006a) (ReplayFast.packedGroup 6 0x29f454080ad150610d419d802d001202e40b48a7708ba016453f82bb001603c403a85cd001e00041dd82e700e2025426e8153076a0e52007ca7d005629e415d8a89000a02b4541808503da20040ff823c800b2a0453e80ad1b6e1f3c00c8cd1031a081c0198da3024a232c4698df5002e29fc3438ce9010204246738a83001e3a64719802b181e29e45fb8d1117be281c63980cb16b6159c0ad856918b2304c64b8005041a00440cf400f801e368c540803381aa00b400480b902d229dc03d80f101062db2007cd11003233440c68a6b1c66081c2938055001e36dc50387cf11a632445f8804719c60f4c064400f9b6e003c53e802d0012063401c8c8114d632440858df5008a281c1ae806a801f003c0568df4801f003c3438a7e801f339c64b8e3316b6003c54483351902156464180d5003200b400480b902d229dc0858165016a2a0c2e6822905e611e40ba8bd10b8a05c429081cb09b613840898b61038a00ca02ac045190200e453e40478f9e0f4c03540458056005c5ef8c3900c900e606a802b14f200b400480b902d22a2419a8059048a049c27484e7016a00341be8bb0801f0354719802b14f200b400480b902d2062c5448a77007209ac0078139042a0cd43e781ad1502148408580b50dde01ec0418b6d019e2a0c1148a7f092a0bcc0228a8908f2153c0158a790eb232c40b9843a808b011419181070d9603b404e84b90b2d01160158c0f003233445fb80548073005c5ef8a071c6600ac6078a79003233445448bf700720c8c19084950f9e0cb4639875909de15a201ccbf7088e005c5ef801919a231dc60981c304d215a2015c009005a01dc0858a8314fa29fc00c8a8914ee1724015814f01aa1b944a58451022e058c08e8039008a043c1ce839f0ade064c12180bb0a3e08e44a84045950229ec01c8a77001200b40858a830056252c06a86e508a22a240a78163151e0114179854f07ce05944c58985130629fc08b8019017205a403d827100c226445b48c8b10aa129c24f86cb095e07cc02381b3105d00e6004802d02ca262c4c280d502c6042c541894b14ee1b9422882f31512153c53e8521036a09c4540402b94fa2a2453f8313001200b403b810b15061724179854f017205a453b833b086a023c54086e300f600e429081b5038214dc28081ff14f615ec54980830002094c4a688090ed600ac04a807d0656024c18687430e421c7438f819b01ba1b84349887901f900e60168009017205a45448a8100f629dc371810b011e2a0c21a833b0b920bcc2a78a7d14fe2da425387e100ae1a3c031800900ee2a2454083510112262c4c28a7d00ae00b40858a83086a0cec00c85c905e6153c53f822900e207cc01c8a7b02ee01840d9821b0ade0cb40718391083602ca031c0fb00c61a5404a8a7b007300e40348934811300b400480b902d203d4038811e80ef2a045448335001200b40858a8314fa29fc00c8a770dc601dc0e085010452153c2e485450fc2129c044808f03e609e4058856f01aa137a023ca890ade0cb456183748007000c0234169800617c205fc003017d02b600180ac82bf000c0af40a78006029a054c003015101d6001807482cb000c03a415b80060642081c003020503d600180f480f7000c03d414f800606020a5c00302fd05260018406827f000c136413b800605a209bc00304b504d60018198818b000c062413380060592095c0030519045e001811681c3000c07041278006053a07dc00301f5047e00183728233000c09f4113800604ea051c003014504460018132821b000c18d410b80061ca2080c003023d03ce001811881e3000c5e340b1800602c2074c00302190396001852881c7000c08540dd80060402038c00300e1035600180be819b000c07440b98006039205ac00310450236001873a8107000c05c40318222044c1c64017803233445fb8c97019a339c468401180062a2419a800b0ab232c43ac8c23017e29dc15d8059049200946458149110a18ec54040039502005c6db818715062a24018808314fe035423f81a314fa0c4c21087cf033a325c5fb80cd025603c466881a514d6339c468868719d214bc1c38cd701e629dc53d854f066a2b1c0de82c107663a647048809005a37d400881371c661da44af82df097a368c0c4815b030e2a2423f8083044e16e40d18a8314fa0c4c2bc80dd055603542108335005a004470e8e1f0f160f741d78279065a000c2b78051137a0a7200bc08d01aa29dc0c38a89150611fc0d18a7d14fe0c4c093819d14f6153c19a8ac7037a0b041d982270b7215e406e82ab0c0617f4377880905e60d4c16b832902f2186c0df830b1272005c1cf83a1070a12ac1c1822d026a0cb41b38bce811b061c5418a890062020c53f80d508fe068c53e8313024e10843e7819d1902325c5fb8447019a04ac0788cd1034a29ac67388d10d0e33a429783871b6e335c0798df507fa29dc68882270af2038c74c86030bfa3824719842f1b46281c05a8c7316b6159c0a580670f1615a4046825e831316e40c38a83034629f454483130af211fc093833505e6153c00b822701c6180c2fe84d50b3e04740bc818904220e140fd40d5830e2a0c041809103462a2423f85b90a9e0bcc2188335089612d408280d50af1068e5448a7d038211fc5b4419d951229f423f8244830f29f4544847f066a)) (q (ReplayFast.packedGroup 6 0x162c0278c130282272c021400b802a33440018c0d02620bc4092868719ce082c005806f052614bc0078011001e00543438cd1000a339c1058003181a04c41788125001601bc2978a790106033470487cd022236dc6d1835717e204f2008cdf509ea0074084400f801e1f3400080051506003c0048015050608a41f2400f8016003c0018c0d052600540378e09139600447048003181a0a4c00a8cd11a22059c00280cd0106000c53c8db70222368c606801500de0c5c50387cf022900466fa801c801f003c5448b5b19c2071c64b801514f62a24003800500063034640829319a234440b38083019a004434c801a802300040018c0d190229ec544800714f2252c06a8293002a334468881670df6339c343891d0022304c0d48bf9125e006a008cdb7000e37d40e18e091c21003e2b3800f00220064009401195121ce471981c714f60042007c001001200540018a790df600141148a8900ce3a6474d84790a9e298c00980d51296040c085813f016203845638a83130a262c54781b102a9002e0008009002a000c53c86fb000a08a45448c811906156402082a3001606d40038a83089613e406a894b020602c400781d700761b2c1cf839d074e0f2c2e6823312a2043200ec01519a234440b38db707f9006e6db8df51b46281c0578e091c2100660008a63002a000c53c8c0d19a22a240038df51c1202c47088db71b461f3c6398a071a22059c64b8146802f0004544854f000629e437d8c0d000a339c11480151296040c05880e11b6e368c08d8087000e00945418df5133e0ddc1f28e09190203bc0a28e1117f2142c688805280270004531801195120c4c006c001000e0482004c0011512145419a800707422a0c2a780251831000e00080050452005454482bb001a2a0c048844b00062a1c0ca80d5092a0cd402c80090036007401e8515025a013405080370e0620340dd83a1014e14b42308367043608641bc855b0aaa1c5c15787a68013000402c8a87092a065400a809118ba0aec11480090a621b2c246812f0612050c036804b08c20b1c2eb80d904b22932001c001001a2a0c2258002801b0004544800714c500260008195057608a429881a1001a027c0af8328800b04cc0008011002a2a240028123002e060c19a8a7b0ab206d40a48a83089611dc0b78515065a022c15180410746291424680ab14f20f2c00589570406045c4a58788800b005c0ca8a89000e2a0c0028021002600045448007150600140108017032a030c37d87010dfe069c53c813b057604ac00481430e5a1b32009c019003e04dc009401f8a7a1b34111822500fd006606a800995120b8c54885cd037100160008a89000e2a0c0488011000a030c37d8703074900160008011028a2a240038a83089637d419a87cf002e065400a86871c1203546db8005000214f454480071506112c0488017032a00f4028852d013200640048a78800b1b2c196828306c234444cb8005002e14f406a8a89000e007c541400594f2303c05e80b718ba001402c809d02ba06dc06085931d36026c4048e330f1232045fc8bfd1b4603e401480ff02f6281c1ae814d18e605b200fc01f0446089408b83d1014a2d2a00fc0011506112c2cb8079004a296a00bca87026e005a00cc3b30f25005e543800114c62a240038013800205f4544854f150602fc13082f301a200d419a8545085204140008a8901a2112c0be8a6300220cb40028b5114f20b3c5a581170a9900460008a89002e03545448195002204dc00082e316aa004c242844b026a2a0a00bca87002e04dc2a782ef0032000453180071511006652d80d1030a309a00bc0011512112c541800714c5004e0008b5502c2121409a808d0b9a04041f5818502d613ca008c023003e0bbc02d400f80022a2400589110f120d2c2334009805e20341678048800b29f4001c00315122a0401240039512000400280e5002a334402c8db718ba2a0419a8009000e2a0c6fa80910006000454080050012001c541833501ca0aec02c8015001e004415082a90a9e2b242e4811d004e039c06f87770026005c039401180020014004800f01ae02e45408007150602440728059002a05a409f802709821734365801107d5000e7428a5b0a9e0c4c2e480eb1c1205a40628011020a15ec6408e3307c60bc400c82290e5a049c05180fb1a22055c5638c27147200d459c80f7099e288c5af82350b7e2fe406d846301d20ae401881191b46025c5358167181e2ff44d6899d139a32441fe8a07007e3a64757858b0005006600083350a9e04143658a810576016400a81c907ca012c15080130b7e0cb402f819707f600ac5a5801880570004564815901be005a012c00105e614ec531401981d22afa00bc4610251004e0b4805c80230cd4012802302d62ec2007c00101722a040038a83066a039402c8015001e0a9c1518169027e031400980f1004e173459c807101d210742fd81531745003e0008a8101ca024462e82bb002a00441aa818f04461b7c5cd800e8023000405c833501ca00542bd8169027e03140098027098203cc59c80d304f607343c4400f866a01642b78b210de2054407440098002298a002c00115022a24002800714c500164998001805a2a040028011001202e40b480a914fe2644000800e800b2a24002800b14f500465408a7710120014544802b14f2) (ReplayFast.packedGroup 2 0x2a0453e8a7f0002000c53c86fb1296038454481031c1200540058a630626153c7428009181a001467382290d0e33446db8007004a00345418df504c2296c71980b1002e052c1f285c907ae1ce46d180c7012e2bf46408bf9139a05140378d110592))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400088040000040400000000000000040200040a0000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400088040000040400000000000000040200040a0000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400088040000040400000000000000040200040a0000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 77, 79, 86, 101, 110, 174, 182, 206, 215, 219, 234, 250] 0x4000400088040000040400000000000000040200040a0000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j11.mp hpred)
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
    exact (j10.mp hpred)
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
    exact (j12.mp hpred)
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
    exact (j8.mp hpred)
