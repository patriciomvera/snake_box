import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c631461883)) (.fork (leaf 0xe21a433865) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1422744d895) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f43d875) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x5d03a)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3746684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10d18f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b232463889)) (.fork (leaf 0xda1ac2682d) (leaf 0xce595242))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1de3ac5786f)) (.fork (leaf 0x14227c4e899) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d639c728e3)) (.fork (leaf 0x19623445883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc48831) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235462895)) (.fork (leaf 0xf21dc39837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d22c454889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16e27c4c897) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1d239c728e3)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21a432829) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba3546685d)) (.fork (leaf 0x2022043c841) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x18620c21803)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1de39c63867)) (.fork (leaf 0x1a625449883) (leaf 0x13583a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1ea3945a8a5)) (leaf 0x1f62fc5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1181cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1f63cc71873)) (.fork (leaf 0x15629451883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2744680d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x20230440841)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1be35c69857)) (.fork (leaf 0x106a0b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1762bc5582b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b22644b889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xb6565234)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0xf21a433829) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2ac4782f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61dc39863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e2a4538a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a224447889) (leaf 0x110619268))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ba3544e895)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10216d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c4688b1)) (.fork (leaf 0x1822844e891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1cc2b837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1762b45588b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x10d197) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb255d2b8)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61ac3184b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x17e2844f81f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13224444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xda1341680d)) (.fork (leaf 0x1622bc56891) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3a43c86d0d61a834c49052)) (.fork (leaf 0xfa1d439855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15229c52889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1ba354668c5)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da344668c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3b472865)) (.fork (leaf 0x15e2444788b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2dc53837) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x5)) (.fork (leaf 0x1da2c45682d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13e2744d893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xba56d236)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 105 [106, 107, 109, 121, 73, 41] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c632c61883)) (.fork (leaf 0x1d21a433865) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ba2744d895) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021f43a85d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x72064)) (.fork (leaf 0x17e2c4578a7) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61dc39863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x10f1a5) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x11518f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d232462889)) (.fork (leaf 0xda1942682d) (leaf 0x122894))) (.fork (.fork (leaf 0x105145) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4e821) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1962ac45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1422741081d)) (.fork (leaf 0x10e1b1) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc39857) (leaf 0x129822))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1378be))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1f63cc758e3)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1d61bc35863) (leaf 0xc8589310))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4d88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x18622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16a2644a893) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0x1da3ac568ab)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x124898))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x10f18d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xde19c27847)) (.fork (leaf 0x17e2e45b897) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e434859) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1722844c889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xb8569236)) (leaf 0x1101bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 2 3 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17a2744a81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c23746a89d)) (.fork (leaf 0x2022043f871) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c234466851)) (.fork (leaf 0x1e61ec39833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1141f5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1d239c638a7)) (.fork (leaf 0x16228448889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xe21bc3382f) (leaf 0x123896))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c22844e821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2744888d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1622b41882d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b235c63897)) (.fork (leaf 0xee19c2b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10ea1b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1de3b4758ab)) (.fork (leaf 0x115197) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xb4561234)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1101c7)) (.fork (leaf 0xe21b43582d) (leaf 0x121812))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x116a2b)) (.fork (leaf 0x19226444809) (leaf 0x130830))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13a2540e815)) (.fork (leaf 0x1e22c4578a9) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1d432855) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x112a23)) (.fork (leaf 0x1622a452889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1da3ac668cb)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1021c43786d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea39462865)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10615d) (leaf 0xd219c32863)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61cc3585b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d638c658ab)) (.fork (leaf 0x1762744d88b) (leaf 0x125643484))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xbd5732e4)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a631c61883)) (.fork (leaf 0xd219c32849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646b859)) (.fork (leaf 0x1021f43d85d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x6704e)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61d439833) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x11218f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43282d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x114a27)) (.fork (leaf 0x1822844f89d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce394718c3)) (.fork (leaf 0x15623c45883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622b448831) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21dc2b837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c64869)) (.fork (leaf 0x16e27c4b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1de3ac738e3)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca35462845)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba3544e85d)) (.fork (leaf 0x12622c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1322240c809)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16e2bc53827) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a626c49883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1ee39c5b8a7)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a23346588d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e638c69873)) (.fork (leaf 0x1c629c51883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da39471865)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10960b264))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xda19426845)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021e43a869) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe214427811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62bc5582b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1722644a889) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x11b806)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a433829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3783f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233464851)) (.fork (leaf 0xf61cc31833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16224446889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1111b9) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d63346588b)) (.fork (leaf 0xe21bc3582f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227448821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d639c718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c69857)) (.fork (leaf 0xfe1dc33837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1762b45582b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1101e9)) (.fork (leaf 0x111197) (leaf 0x138840))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb355f2bc)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(bitC h 27 1 2 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d61ac2582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x19224444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xde13c1780f)) (.fork (leaf 0x1622bc56831) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x10f1d3)) (.fork (leaf 0x1ea1d439865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722a453889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x13683c))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1ea3946a8c5)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da374688cd)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x12581a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da39462865)) (.fork (leaf 0x15e27c4788b) (leaf 0x133836))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1b235c2c857)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12c828))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x7)) (.fork (leaf 0x15a2944682d) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63ac718cb)) (.fork (leaf 0x17627c4e89b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbc5712e0)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21a433829) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ba2744d88d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23646a859)) (.fork (leaf 0x1021f43683d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x79072)) (.fork (leaf 0x17e2c45782f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1131a5) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c718a7)) (.fork (leaf 0x14224447889) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1da3345688d)) (.fork (leaf 0x1722d454839) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d234464889)) (.fork (leaf 0x1da1b42682d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023c4748d1)) (.fork (leaf 0x1c22844e899) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d6394718a3)) (.fork (leaf 0x13a2444688b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xda19416825)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc33857) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762b4558a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239464869)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb155b2b4)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1181c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0x120890))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3946686d)) (.fork (leaf 0x17e2844f897) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x10e1dd)) (.fork (leaf 0x18624c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc568a9) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d439855) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1101a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1de3ac578ab)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba3346584d)) (.fork (leaf 0xde19c2782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x11718d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2e45b837) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x2023c460881)) (.fork (leaf 0x1622b45288d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xb956b236)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21e434865) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x2022043e841) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12620c09803)) (.fork (leaf 0x17e2bc4782f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e234466851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1a22c448889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f62f45d89b) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x10f1cb)) (.fork (leaf 0xfe1bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc71873)) (.fork (leaf 0x10e1a1) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ee1dc33837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1762bc5588b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1422644b889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xb5563234)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19231c62889)) (.fork (leaf 0xda1ac3282d) (leaf 0xcd593242))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de3ac7386f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846c8a1)) (.fork (leaf 0x11e23445883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822c457891) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf21dc39867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d22a452889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16e2644b893) (leaf 0x11762744c))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c436851) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2b452825) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xee1cc33863)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23646b899)) (.fork (leaf 0x1f61ec3585b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x5a034)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d638c5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11d80a)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19631c61883)) (.fork (leaf 0xf21a433865) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1422744d88d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23646b899)) (.fork (leaf 0x1021f43d86d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x6604c)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3344684d)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x11018f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x10218428821) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d232463889)) (.fork (leaf 0x1da1b43584d) (leaf 0xced96242))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1de39c5786f)) (.fork (leaf 0x14227c4e891) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639c728e3)) (.fork (leaf 0x13623c45883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622b454831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xf21dc33857) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1d22e454889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23a473869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0xea19422825) (leaf 0x1da3ac728e3)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca33462845)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x20220438841) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12222408809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de39c53867)) (.fork (leaf 0x1a625c49883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x17e2dc578a7)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a2334658c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x105147) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c629451883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2b44680d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xba15426845)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021e43b869) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1422644a889) (leaf 0x139842))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xb6d66234)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21a433849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422744a88d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23646a859)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x2402803004003004)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61dc39833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1de3a473867)) (.fork (leaf 0x14224446889) (leaf 0x110619430))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ea3545a895)) (.fork (leaf 0x1101b9) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21bc35867) (leaf 0xd259d338))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e891) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19a2744688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xde19c17827)) (.fork (leaf 0x1722d452895) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc33857) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x10e1e9)) (.fork (leaf 0x110197) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb2d5e2ba)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x10e1ed)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x15224444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xea1cc32855) (leaf 0x128820))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2744c895) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1da394668c5)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a23346288d)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da394628a5)) (.fork (leaf 0x15e27c4888f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1b23542c855)) (.fork (leaf 0x17e2dc4b837) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x85)) (.fork (leaf 0x17a2b45288d) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac5586b)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xbbd702de)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c634c61883)) (.fork (leaf 0xe21a433849) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f43685d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x73066)) (.fork (leaf 0x1de2fc588af) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61dc39833) (leaf 0x12681c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1111a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x12223c46889) (leaf 0x134838))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc5a839) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b234464889)) (.fork (leaf 0x1da1b43284d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1822844e899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d6394718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x14227c1081f)) (.fork (leaf 0x1121b1) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc39837) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb0d5a2b2)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 23 1 2 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x10e1c5)) (.fork (leaf 0x1d61ec3786b) (leaf 0x120810))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4d81f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x14624c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21d439865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2644a893) (leaf 0x114621440))) (.fork (.fork (leaf 0x101163) (leaf 0x17e2ec578ab)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19a32c6284d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ca38c52865)) (.fork (leaf 0x11218d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xee19c2b847)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be35c63897)) (.fork (leaf 0x1021e42c839) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023f460881)) (.fork (leaf 0x1d62ec5582b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1b22844c889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xee19c23827) (leaf 0xb8d6a236)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(inc h 2 4 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746689d)) (.fork (leaf 0x2022043f841) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11620c05803)) (.fork (leaf 0x1de2fc5788f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e234466891)) (.fork (leaf 0x1e61cc31833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a228448889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2ec5589b) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x10d1cb)) (.fork (leaf 0xe21bc2782f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63dc79873)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ee1dc33857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x110a1f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de3b47586b)) (.fork (leaf 0x13225c4a889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xb4d62234)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1111c7)) (.fork (leaf 0xda1ac3284d) (leaf 0x121892))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac738af)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023846e8a1)) (.fork (leaf 0x1922a444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc54831) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea35469855)) (.fork (leaf 0x1ea1d432855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1141f7)) (.fork (leaf 0x1722a452889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744a815) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1b235c6a8d3)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da3346288d)) (.fork (leaf 0x1021c437869) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ca31452865)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xea1cc32863)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1f61ec3985b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x5702e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d638c6586b)) (.fork (leaf 0x1762744d81b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xbdd742e6)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 3 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a632c61883)) (.fork (leaf 0xd219c32829) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13a26c4a88d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43d83d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x6a054)) (.fork (leaf 0x1de2c4578ab) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x10e1a5) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11318f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc5a899) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b43282d) (leaf 0x122814))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844f89d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce394718a3)) (.fork (leaf 0x19626c45883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1ee3cc738e3)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d61b43584b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3746689d)) (.fork (leaf 0x14622c41803) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x15222414809)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x17a2ec568ab)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba334658c5)) (.fork (leaf 0xde1ac2782f) (leaf 0x124818))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea394718c5)) (.fork (leaf 0x10e18d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xea1942a845)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1ee35c69857)) (.fork (leaf 0x1021e43a859) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023fc70881)) (.fork (leaf 0x1d62ec558a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1b22644a889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xb7d68236)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 2 2 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21c434865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13a2544681d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c234466891)) (.fork (leaf 0x1e61ec39863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10e1f5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1ee3a473867)) (.fork (leaf 0x1a224446889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe619431823) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d63346584b)) (.fork (leaf 0xe21bc3384f) (leaf 0x123816))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844e821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d639c718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x620bc1682b)) (.fork (leaf 0x1ea2d452895) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be3646b897)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12a824))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1d62b45588b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f63bc768eb)) (.fork (leaf 0x114197) (leaf 0x1388c0))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x11a804)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23bc758af)) (.fork (leaf 0x13e26c4781f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1141df)) (.fork (leaf 0x15226444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xba1540e815)) (.fork (leaf 0x1822c4578a9) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1111d3)) (.fork (leaf 0xf21d432855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x1d22a453889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1368bc))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1ee39c6b8c7)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1da3446688d)) (.fork (leaf 0x10616f) (leaf 0x12589a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1da39452865)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x20238440861)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xba15422815) (leaf 0x87)) (.fork (leaf 0x1da2b44682d) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1762744d893) (leaf 0x125643274))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbcd722e2)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 3 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19a324628c3)) (.fork (leaf 0xf21a433849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13a26c4681d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b235464859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x2102202402803004)) (.fork (leaf 0x1de2c45782f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xee1cc31833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1171a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16224447889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722d44c839) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d236464889)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023c4748b1)) (.fork (leaf 0x1422744c821) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x15a29416825)) (.fork (leaf 0x17a2e45a895) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1cc33837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239454869)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xb1d5c2b6)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3945686d)) (.fork (leaf 0x17e2844f88f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c4578ad) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xfa1d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1131a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea19431825) (leaf 0x1f63ac5d8ab)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19a32c4684d)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239452865)) (.fork (leaf 0x13e2444788b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2dc53897) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x20238460881)) (.fork (leaf 0x1da2c4568a5) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3ac658ab)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xb9d6c236)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a432849) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043c871) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x14620c11803)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233448851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12789e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1de39c638a7)) (.fork (leaf 0x340580a012223846010) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2ec5589b) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1131cb)) (.fork (leaf 0xde1ac3384f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14e29451883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x132834))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1722644b889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xb5d64234)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43582d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e27c4781f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13623445883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xee15c1b817)) (.fork (leaf 0x1e22c457891) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc39857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1722c454889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23a473869)) (.fork (leaf 0x1ae2644b893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3746688d)) (.fork (leaf 0x1021c434851) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2d452825) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xf61cc35863)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23646b859)) (.fork (leaf 0x102a03) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x5b036)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11d88a)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf1c6f444c5878e379a1bdc37b1a0113061bd8cfe894b0dec67e449b86f633ea249c37b19f105360a68cf289230534678448f829a33ba241c14d19d912060a68cea829f053c66a447f829e334a23ec14f19a111ee0a78cce88f3053c66644778016331223ac3b718e1118e1db8c6e88ab0edc6364451876e31aa227c385189d0eb61d68c3e88870eb461e43af875e30c21dcc3af185d0e0661083b90702304a220c3b9181d10fe579882888732bdc2bf442995ee15e21ffcaf30ac9090e121882516110f9653e85b90ec90f8e04d80f487c31a6439443df960a117c1ecc25d058d0f5e39686750e0102ae05582fc87ab380c702825f84be2c121e3cde3000237921e2ccd70cfa33621e1c7830f0a1e1c3c4830d112e226c58c43c183462bea1dfcb0500a60b3403480f8877b03d401680fa876328ec57d805d16090eae4af896105fd0ea658182ab00ca0aca1c1cc4718920dfe2dd8afc829f33241898cca829b339c674814b82961a943538aff029e2c2a0a5cafb0296053457f86a916150df666b8b4f19b10dee67a833319ed0dc62fd8b0081d732d46598b49191503a60748c9e8017002c6578c9f0386002c1d983b7195e03ac6308c711906002c1db8385195e03ac6588c971932322c63f8c6f077a317a0e1cc75168e31da075cc9f18ae2cf462c400b877e03ac1db8c73076631941d88c55075a31140e1837b06fa0dfc1c1837100163e747cd8bd48017002c5f1437186e22fc21c1c3a917f50dfe1c18c0886fb0dfc60c437b86f630a20e1c3ab186d03ae1db83b3070a0eb41d78c87191231d463b8c7118c2318c62b8c51187e30c4075838106fa30446098c0d1802070c5ff40eb984203ac60d43bf876e0ecc1c28c9b193a322c1dd8c8318e2318c1decc4f188e2ce462443bb991631d45a28c7687730ee45fe830f17fd0ee61be8c00876f319c18d8c6887670e141d88c52870b0ecc1db838507020df46118c25183a30446098c0d1802066c5ff43b7875e30ca1d9c3ad18810ec61d883af075630d21d8c3ad18850ebe615800318590eb661c831118750eae1bd8385184d0dee1bf837b182d0dfe1c1837f180d0e0e1d4838317f10ea61d483ab1f363e645e943ab80162f821d4c37117dd0e161bd838118290dee1bf837b18090dfe1c1837f17ed0e0e1c183851f323e5c5e8438580162f7a1c1c37117d90e061bd837d18050dee1bf837b17e90dfe1bf83811f2e3e545e7438180162f721bfc37117d50df61bd8bf306fa0dfc7c98f9117950dfe0058bd886fb0dc45f3437b86f60df47ca8f9317990df60058bda86f72fa41b8caf517c9002e5788bd6801300245c3800a86b300245c2800a86a300245c1800a869f00245c0800a869700245bb800a800f00245b0800a800b001459480068667001459380068637001459280068007001459180068003000459080028627000458f80028623000458e8002861f000458d8002861b2bdc5798b1486032bd45788b1285ff2bcc57b8b1085fb2bc457a8b0e85eb002c573800885e72b8c00542ef957e002a176cabd00150bae525800a85cb213400342d79096001a16ac849000d0aee4238006856f211400342999086001a13bc83f000d09d641e800684e7202c00142719012000a137c807000509b6402800284d7200c00142699002000a133c7fd000509963fa800a84c71b0c00342618d82001a126c6bf000d08e635e8006845f1aec003422b8d72001a114c6b5000d089e3328002844b198c00142238cbe000a10fc5eb000d08762f480068437179c00342198bca001a10bc5df000d083e2d28002840f166c00342058b32001a0fbc597000d07ae2ca800683d3164c00341e58b1e001a0f0c58d000d076e2c5800683af151c00141d18a86000a0e6c5410005070e29f8002833714f40014197800e14ec0024193800e14e4002418d800e14dc002418b800e14d4002417f800e14cc002417d800e14c40024179800614bc0004177800614b40004175800614ac000416d800614a400041638006149c000416180061494000415f8012148c005415d80121484005415b8012147400541598012146c00541578a2200220aac5050011054e274800882a31394004412b89c60022094c47f0011049e23d8008824b11e4004412386fa0022090c2750009047e1398004823b09c4002411b84da0012078c269000903be133800481db099400240e784560002071c22900010386112800081bf088c00040dd843e002206dc21d001103360b180048197057c00240c782ba0012062c1570009030e0aa80048183054c00240b382a20012056c12b000102ae09480008153049c00040a7824a0002052c1230001028e09080008143047c000409f823a0002046c11b0001022e0568004810302ac002407d8152001203dc0a7000901e6052800480ef028c002407381420012038c09f000901be03e800080db01ec000406b80e60012034c0710009019e037800480cb01b4002406380d60012030c069000900c60338004805f0194002402d80c60012015c061000900a60188000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1a9657f81f503da0fec03985ea835706ac57d468f842a1f5457d846d00ba0f02346c147028a2bfc3ea8afa8c1729dc5398b188acf2c2453e8a81160e08fc1e5454b86a62dbc1a64519960a09ec305450391ea23c458c44778a062c3211dcb09047610141e7446386b60d5a227caff0b9614621fbc46702d610da1ddcad90acd085658082150fbe2bea1dbcafb0d46174a1d9cb0303d2081c4424341868223e4583438587ee2c2a1bec46d0bf50dee187854a86530c5c749432595fa1d8c5d0875e829f19cc3ad414d95fe1a6c3c2877881d30ca41928b1681cb39641748e5a80170df4346837b029a0eb4672814f08c6113c005838507660edc6628cb3198e31d41dd80e518ee32d43008c4881cb313c63180e918ea32cc0728c5681d331c462f8c6f190a325c0748caa889f113c63f847701d6324a231c47701d6118c64b8cad0016331a346cd051a1d0df66918d210d1a34441be8d128d1b0eb46708491098211fe6828d0c875b11fc3468455195a0eb42318c988d1b330c22a8ca7193e330465a8b4b196511561d68c9519260eec1d7c38118f50eb61c0844f19010e0622a868d0d1e0eb41d7868b07011a3e1c18c4c8d1b198462e468b9836017c60e46899baa001c6eb46879c2200147094685960a387c1478e208a831a142a08b091e6a28b4799468596061a142a08b091e6628bc79a468595f23ccc2268f348a833ccc2258f34896b12d47af85ed1eb912d658485411ebe12d47ae45418a822c32341cf7f06b23e0223acf8700123e22231c44f190a11d433083b318c1113e23186830706113a341c66118bd07b60f68afe8d0319ec3ad467195fe1a8c3ea877c8ccb04fc0d881aa8cc72bec0da80510a11198662b809d18b1149e6598cb50caa193c18641a795fe1a8c3ea852683472bec0d180c1034d197e18d83008cbb2c3453d8a6e8cb70954144822c8c97155c3814643896a2954253464180020a0411a822c882f3c5c20b8f188c7722a42d785a68a23144417f4635918e2c1a318c75915f918b604983008c333a94753858112262c1a30bcb0d14ce2ef453744b5896a17b458444a389462c32305cb0509ca0c04304c0530a4918165868aa912a6299a078c31901e20c72273c14b09ce1a7c58585fb84ba0fca2f9c94b129a0bfa2f8c6fd15f117b65478afc87532c0c15983a916120f4c1e5811f018e0c022f5c405080e0c022f4c3a7074a0bf22f3c895113e0c322f2cb07119a2ed446745e391922c1a2f0c97f1611177e3288653163117764dc89b5136626dc186864b0c9a2c622edcf1713763c622ecc90f122a0c322ebca1b10a6281a225c44b144a2c0a2eac1330a5d174e3918afa8ba32c24203813307a110fe5818b0705762324121843e8b9f097458245cd9616094c20285c587fa2d4c1fb45bd95fe05040fd81ee80bf017c58241ff9b1607fc6c645bb8cae196458c45a98b5e18722d2cafb160a15d42338545058e068c077803581820c02013cb010f5100965548aad1616146c57f4023806a008c57c8b010f8217d43d44023806a009c0118af916021f043ef87ae80470184011802501f1168e7b284df1ecd15067ae8f5f0a8229fc58345a18f821ea22cec90712020c322cdc85312be281a2ccc53714cd165e4ab895505fd165642988868b270b2c58245919a7e354a2c7cb010f6115964688b06843b0e242b24219843a086430d458d883a2c5a2c5cafb035a2d4c28445898ce2199a2c2c69f134d0d3e7a3834f1e911606752832d1d4d15fe78b8f19138a271c186457d861a20644684577967603e22b8ce7b1d1d019676d834b1db900de7b48570804f00d401b8065004e008c187857716022be45818a2315f61f0428f8b05059611cc5048a0d10a6089417f85f70f5115de2bb8b0d09f2009c012834c8af71dfc57f4579871e127a2bbcafb006a2be401b8b0300ca009c0118b050a4a15d416584731616254c5118a0c8aeb2c1423382ca86a30d447b9457186a23dc2183c307160d15be4da89b3163115ae34f85148acb12cc253454f935a2c2a299c2730a65153658182d505ca2212115caf90f8208aa122c24510462c22115caf90dfa08ac37d4549961626a45e389ac8a8f12cc250453b956614ea183c30716ce0c222a2cafb08ce14222a1cf1708123c622a0cf5d09763d7a29fc90316310d467b683511edd14f62838a668a771a8c3bb4537915a14da29ccb010f821f6c2fa87aa841f083c17f453791560bfa0d6c1ad15f514d610e822f061914ce11282fe8a632a745538b188a5f0f3c5b383d083f3362c0fc8d8c8a5b207c53c897e8a572c043d745018a022c1a294c3f916d60fea293caff15561dda292cb05059a2da416542cd859a2c1228fcaf90f82147a291c4a11619148640988868a3f2be42ae8a230df509fe13f827905f9147658483cb07a6031c20283008a372bec0a484610781146657f8aad0eed1456189866f0ccd144e0a483f28a232bec34f87228a1b0c4c33786668a170cac19383008a13069c57d450792b6257417f45058732140e267849c89ff23cc27f45018576233427fc8f7061913f657f84cf012a07b227dc69f12ba199a276c10102060c02275c4d1093913a645088a505fd0aee58388c905762332273c69d0d3e2bfc2678b0a89cb0b4c16c830089c73e3c7cf43c7878e37ba26ec3c71bd9135e1e38dea89a7) (ReplayFast.packedGroup 6 0x1f4e6c48d9c8f8b361c6ce47c39b12367a3d8cd5b1ae11ebe6ae8d728017002c6a647ad8016352a3d5cca309010e063d5838118f91eae63c8c9088eb3ddc23a44c19eea11d2248cf771ef511fe7ba8f7a816f02dc69a4441816e34ca005c0b7001634da1d6c4411a3502de3d5847f0982124405b83ad19c51eae2208d1e8f53110468e44759ef211d21a8cf6b06a112d67ad84b48f4b3d6425a46d59eaa1b521a7cf31069d1e8e797834e89bb3cb426e47a19e56137226bcecf09ad134e76684d280cb3b2c0328ed11da901960328ee08f3f391c3cec3d51c61129670084a4893737fc24d448f9bfa123a343cdfb091d1a166fb848287ab131434286871bea0f5470346878d0e3852342c6851c450f1e6e283c688f7370c23d44519b821142359cdbf08a11a266dd8442898b1e6c26286891b721acc6e546898d1237623cdcda30f33363c3cbcd790f2b358c357cd510d1734f4341cd29092711e468a448199720ee223cc6610d06124c2408cdb196e11e2341cd051a0d1986650854198f232321c1cc0d0705138e605838288eb138c23a86831f0911d623a8f8c89c7138c2a086831f05150623a8f8a869f0d3c7a285411e750d3e1a78f4e89bb13747a185411e7113761a78f4c89af135c7688ed889af019477244d389a63b4476b44d380ca3b8a252c4a509a60f5470744d38d0e3872252c6851c55126e24d84a507aa3832252c6871c35126e3428e28891f123c24d83d51c15126e3438e18891f1a1471344838906123c1ea8e08891f1a1c70b44838d0a38921e3c3c709061acc6e944838d12378223dc4dd08f61acc6e8447b8d12377a228c4d708a21acc6e744518d123772221c4d308861acc6e644438d12376a220c441094a02dc66f848e8883341468543b98772126c241847b19b90ee66828d0887071144330838308860ee4220868a8cff19fc57e461992a219cc11045ab90ae0d322d3cea51d4e1864357436f86ca0dba188c3110b56169a32dcb0b099a1a9a325ca0d08de2c1231dc0010cb504b6189838d026204b22efcaf90e62192a03fc3110162025403f456794f6159a2e7c3110c75151e2a38b0c87fb28ec5858a410b9e0ff22c4c3130b11175658484070ba917764d989b50bbe1772116c001046a0e2c11647938622021403f45a98bee16a21ebc3d715f11e4610a87e689f70c4c27d45058a0a2c323c0c31d16d60c7a3b1c61f172218923b0cafd0ec62e4c3b043cf9612046c08f83ce82cb0ccc203813f036204cc0b244a189422c322bbc57701f914be2978b088ad725742b5477f8f622c02057c31b015d1c963928afa893b127458644a7894e2c321f9c3f316151df63be8afe8ef31de457f475f8ebe2bf23bdc77b15fd1c9e3938afa8e531ca457d47038e062be2181c303160d1dde000880c8ee72604584476f93522c2a3b4c9b116151d764d58b0a8eb3269c585450f935e2c2a1acc3590a1d1d3e3d68b008e971ea458045ef863617ba3a4c8cf160d1d1e4658b068e7f0004116473d919a2c1a2cfc0030b3d1ce61a5893e8e6b223c5814733911a2c0a1e5c3cb16111cae189812c860b0c14583430b86162c1a184c309160d1c8e188807e85570aac5814721861e00ca0d4c1a915f50aa61548b0287a70f4c58443c987922c2238cc3cf16110f361e68b0887a30f4458443f587ea2c2a389c3fd16150fee1fd8b0a87f30fe458541a5834a2bea0c2c18515f101d600180748303060457c4187830e2be20c4c18915f10886189866683e307c457f41f383e62bfa0f7c1ef15fd001e003822083eb07d457f42c985922c12159c2b316050ac61588b02855b0ab4581471193062c22386c98516111c063808af88e0f221458146fb8df62be237fc98716111bf64438b028df30d6456f46f591162c0a167c2cf16090b1e1638b048ddf29ac58646ed94de2c32369ca671619158e3d78b008a2f1d6c57e449f94da2c3223eca691619115624f8b0c881f0c442d3440b8f622c021d7c7ab1601070e3d38b008013002428b40478816103c58b4045808e0114581856315f102de23e80b7197a03ac6598cb5197e192464f8ca3191e0ebc63a837118ed02de3698455193e070c36980b7075e324463c84510cc20e0c22183b90d1611046058b2f1819070e6458c8f03860eba05bcc75016e31da2cecea50b3a3a9a375cb010f51009e58087c1004d060e0c18af88dd30a2414882fc8dcf2c3455586168dcb02fc05e82fc8dc71eec2dc86208dc32bec0b9814307811b7e69c87351a7514b62968b088dbb0e4c17e43e195f61cb41f042cb960a0b1c165824f0db701a418046d994761b5e5068bb914091a2e3458c1e88ab115465344b5896a3d8a36ac4b51ec11b4e22a8ca887070e0c62546618cc2316a368ca3514191b3e57f809b041a07b2366cb07103e248446446cb95fa16dc36346c991122c0a363cafd0f0e1d7a361cf3d1e7e1b0c2378b0a8d8b11ac22b8b1686df2c1c1b4836f1606207c46846c39e7a28f479f46c19cb20b6c72d46bf863616dc48a85ee8d7b362c3c58d8c8d772bf43c286750ec51ae675288f91d4d1ade3a081cf061a1ad600283008d67372410a8dc68d6336646cd8d8b1b1a35fc5af8d768d5f243458c46ad8eee2bfa355c34d16860d5a157c2af16051aa63ed87a688d311a458246a784ba0ff204fc14907f5023604f808d0781))) (q (ReplayFast.packedGroup 6 0x1e84463c3510daa00dc4b747ad93761054585400b878a1eb44638d25116225a400548c78882002a458c1b91a211b0e77383a31dd10f1666b86c319ae336445883c515f922c609a8af88d872c2433f8cd889c71b0c582438391620e0c2af84e291632be445883830ac2138a458cb0309c601241c1489b91622c1c44d88c7160525c676383731d8925be7be847492d30eb405b49678dbe344a4b1c45f07e5013e02780230e410df61be8b0a92b72c34266821c92b3273c4e6830c906f06c441b495191da214418043279556254c538425384a60c9c19042998532143a4a7c8150bc124fe12e8320927b0bfc2cb86a10a1924ee57c82ff0cde225249cc0390e4124d65868aad093d21ee55684db0641191e5c7861e8b832bfc2e0887a8c8b19143238b1892672c1c12185b90bc524c65c88564925f0dfc2dc8306809b008c0268720925b288c5084929945a24a2495cb03144a1b22494c44b161122de11b8924856f1b2415b86fc8d230bfc34888b6845f145c117875e924b095c39f4373924a24a41b98b02924b2494583491d80761c820fbc20703ee186a14cc2990eb1245e14586aa911b39dc7468e9d11190b7e16f83008953133c25449138e5a0c32488cf111006221c486cf1f1e42150c7828f0a921734e40e38d3a8a532c2c09f84070a51240e36f8d2709890ee67438e991d550e062ea830081d70e0407583b89203398c47ace371c991d0e69c87431a7523be78b89cf1e3123b6583808706560c1a0dccd39037234ea19dcea506763a9a475c4d904ba0c645ba8322916f0eac45b43fb96160e145b483fa91bf3be478548dd813603d2123cb0704862bc412343b7876e2bea46ccd390e8234ea46bcd611ad1093657d8aff0d2e1df41268728842f085c18645d99d4a176475348d19446281a467c28d050e0bf2466ce7f1d0d232e69c873b1a75232602881a4918f37c41228df2916337c41218df2910b100c442452d9612252450d86790a5919a63348220889f2ab42e5844f04521dea1dbc6a314760edc0f28728911b1fd441187f71d7a1fe4269888c8f071e0c45845c58b8a2c2a42bcaff0f0a215a462c5b105fd230e11082fe8b8b096c2e248b785fe19ac11048b18f122c62457ce9d1d5d226e6f882411be520ee02d883a84b3096439f4127824e2c5a44ac6fb03d61c02447ca1714422c62446c7fd1dde221c445cefd11133c3c78f434186820c02443c7a30f420d4436a847f006e1302442c401162d220e3c3830c88b3116458548819ad235fa43fca230d922ec437a487d8b62103a43dc7870ef51166200845907f521e62d6840e90eb178411c86fe90e72bfc34b87850ef921b637e81f70e6915f6583850109fe16dc2be48499612286c4a0884890d710f41fb4869960e207c54685e290bf247c2ae85b90f92187225dca9109762c1a424cb09107e2122366cb07151a1b322c7c7b90b1d02ee05c80bb05f909061218241160d217605c80bb1051215e34d877c90a32c1c11e832706150dee2a9837a82df05bc17e45558aaa0dea427c38d07160bf21d1c963161a0e8c4ac8b0a909b0ab45b282b090972c24546881f0ee5212658486ff0e1a206c33c830c908f1c3416a85e0908b25144a382fe90871ee43d948418af62e943bd41c189a2137c36941bb83760704285483f936e26e4186483d82d62be42d046dd87221b7241dc039017605a4390483984b61cfa10ec21d161920de0998188906b07540e982fc905f08dc39f482d842a070a415c1430e5520a61d0839f05f906060c08b57030517b60d881b5060117162e28b0a897717b425d8b08904f2be402081b5030d20962fe840e86eb0dd44908b0685270a4c14a82fc9043253c4a882fe84d709ac138875884db09cc13687588487090c4108b0290473abc75885811d3239f474344c396021ee42b142db912a0b6c581448f9616100c261871288a31e7c3e28d97100e0f1c6d484510d0a1f846c1848f1c7220243f38d990d12399440585711b5a39dc744847b093638ec7288e671cf23a2c3f88e9f0fee3abc3fc8ebd0ffa134c3d18eef06a23bf42488f0f08ea3c7c01b87a10da9203e7418e9a901b3a0c74a480b9cbe39ca404ce331c911a267198e4e891f1a2424746858d121a12403cd911b4920166c88daa8fdf1a2c6bd479f9aca35ea3cecd651b011a0e3418d5288f311e4698479b9a2e34c23ccc4791a55131668b8d2a8907110c3cf8e6088870f543ce8e4a87ab0f542218483098a37e21eac3d51c69110e3cb84430f3636f23cbc7950f32369a3cac6af0f2e364a357c68b0f2a35f2345c68b0d5e359a345c6830d163552341c4930d063502249c479092634b223cc48108f23462019c00f001a0c3c02c827f00651ade39d81cb0d6d1eae58087db0bfe1e9a333c94706261a7c339866685eb24cc17a89348adb1fbc2b64661948a217a2c3ca450b0d160e56d89d48a832b6c2c144e195b220aa25acad914650926270824887030e043d543b98702328c1dc8661197512061c084810a8232921a7c34f09691e961a787a48f471e8c3d248039e2a3c92400cf131e491ffe78a8f228ffb3c4c79147fb9de23c0a3fccef11e011fde76084d68feb3a8c75a47f39d423ad23f8cea31d651fb67508eb28fd339ec74847e79caa39aa3f2ce571cd51f8e72b8e6c8fc3129471f43c79b620f1a3efcdb3078d) (q (ReplayFast.packedGroup 6 0x1a9458547a98f521fea26bc4d70ff51ace26b87f88d0f1acc34344418882351a44dc0b71a911fee4d687fa894b26b477f449b8936226c2528e408f9b126c71e4473893638ea237c46f161628ec2398afa88df11bc58245258f9a2bf2234c52508d116964f485a4925b05d4517482f9476254c49646e98dd20bf436e882e934b17d44d248b7850e22da535c91f14d51b0e58087db0d8520de41b8af8951f28ec5858b0504ba11bc1f94a8784f60d52230c17308c1113e2278afe95070e2c45b458f8b1e2c02412c5b11049027e58584cf013d294e0bc8a5293b310844ec463b872208dc31d49a393462c1a12dc38b04b61902540c66f044121364268b028f371a143cd4a7f811e03ea15bca23056d29d640f8a1b0df929be53e849e94db2ab424f45e9961a17a422a4a6b8b72299a534ca791619299e40f8a8d11a5298e337851689a73af426944459612111420083d2926b2c344518a7d1269090e451824294c3228c586455195f215444b84a5d8ce6088252dc9531619296648c87388df32a2c37c4243875629f41214a5794a60bfa52ac395072e0bf2529c17502c624f2528c0fb166603f2527c7a90ff10b9e2ed8b0a85c70b8c1738b168d07124c3418591037234924d7ceab00cb26bc75d8064839334e40e48d3a92271cc44894a4d8fae1eca130c2610619292e65a810f196526365848ef31df23c4440187a306a225bc01b86d5131a1e82524c5430afe2c2a173ce5905ce396a171ce5b1cb20b8c58242e785ce2c12432ce5b0d822194581486f9c5e21bc7164a4792ae2812522c361160d290e58081c31732158a520c77b17461de225dc4bb15f928f6585840702820fea519c5c910f128be274887c851f0a3c5824a2d823a0c02514caff1aea1af4513cd7f1b29262e57c855d1315222e3d089ad1115289678f87a08ccb199457d4a138cfe17b2507c1ff03f22c5a35dcafd0f921aea347ca37147e140a29dc53b15fd1a36346868e808f0414083804709d91ac66cd86b11aea35fa417c255105d163678b8f19082e163233ecd8b0f1a363209ac1350cfa2be24ecc409083e2c2c18089c513b1280e7578f1f14033af478784d313ff26b477e49fd81360c724fcc467078127de3de8a290df126ee0a383fa8827104c4dd8b0a93eb03d45a080f684872ab453842418482090c58149f3960216824f1c9e3160127be3eb86ac93db026c18e49d795f6275c4f4cb0515f60154233859300d615124f3c0530aed27963dd85b90c3911a62c982cd08d2097c3ac49e38f721d2a4f0ca7d14e1277e0018337060127760a283f2834f027404d81a693b3000c186477790661dda0f8caff03ea2cec0f841a995f606a459981aa93af01742d249d58f762bf24e9c2150faa274c57f494f96120bfc410894e9397272c58049d3813607b24e7c20d078127360338061030d272e3ea84c293932be409a81868f7f1ee43df81848cff03e403880f4826b04d433f8b08841f075c137820e938703ec2bb808f00a617aa436c36506a50b5e39a886d05ae0c324e0caab0da5073e1b98356839734e469d81cb039e0c024dfc09b063126560828107162d0486090830092e32be433d8a1d0df51e4e04c87928af32c34259857892633c1c3fe87a306a23c3c78f87a10daa00dc4b7453d961a2aac29e492786660c3248dc371081524464bf8b711329223648d89271631221e58389310e8d138e44384e31221221e58484e31e22200c4c688868d8717d420543c589c625c43618e691cf2398c44643ad878a349c57d8af91a2606e41d68d2f1a851fde27188868f5325c43fb406592e20192342c3c50f510f5644d868487070f1444d838307aa393a343c89b0d0d1e561e283830f2a36aa24dc89b09351f8644d87e088830f1422049bd878a0eb223cc383078a11e205bc3c5016d110e1e2889b0706110a3f7c3c507061fba357c3c507061aba241c383078a226c2418e728f330e0c1e287988f2f0f141c1879693630e0c1e287951b491a0e1e283830d05124e1e28383092512061e28383090103ae1e2838301d51146361889b09c625c4228468b878a0e0c3458d808f63002c3d847af80161eba3d1c4e30f450d3e271834e8f4b138c3d244dd89c613723d0c4e30f411fee36187fa8ff31b0c3fc44d392e2134a26bc9711d86135a4d7c6c31dd926b63618eee89ab17dc2fc82fe848b249c37c424384860914583445d89aa117410884f7001126ae2fb85f9075526963dd89a493532c043d587db05fe17f40e146a98d522c024cec6b11abe35a22efcaf90bbe155c398899c8f1b1e3c3c6830c886b10d479349a795fa1e1c19249a58fb61eca4d1c74717621cf24d0c8a711520bfa230c461028a0f024cfc0b501f51c0e57c8703133b2e7c2f84307960e142c183499b86620ce458b49998c96283451d8b0a85030a0414282fc932f2c3455686d2932b0d941a94991960e0d94183498f996a192465943b9960e39fc2c083b88f4f2c043eb87a6931b3c7c79085db1e0e3c2a4c5c7c90df5261e1c183c50926164434186df1a4d26162728251059d260e7228b051cce39a44c0c6c11c9a38b471b497f86ca0d524bec6c312e23bd45848e45160a38e47268e691cf23a2c74e8eaf1d7a134c7778efd12d23be477680651d763aac74c8e871cee25e67318e650d8238b4404496989c63c4448688030f4a) (ReplayFast.packedGroup 6 0xf1673785a3078925f62d18e6f12f9226e6a78b49130d1fde2d187f6901739bc40543839a9e2d2444d83828f2b2d246a787948fd339bc3f445719cde15c223ccb4908f1110e5a48d4f08851fbe5a48d4f0fdd1abe5a48d4f0d5d1e665a487988f2f2d246a7879693632d246a789b089272d2424940eb969203aa228c5a31cde11422c8cd4f0b211a2e6a78b490d151ec66a787b08017353c0058d5b1ae50d462d18350806f168c01b4bb39cde39da5d8cd4f1ab12ebe6a78d56967f39bc73c45618ac22c0c59f82b28ac3247c2b0861c90d3247c4344bad8b721eec5d181e90c392e8e58187bb0dc62e8c3b14bab8b2e1a843ac4b5d961615642a9830d0b2e0a62578c32515e11c8658684ab097e129a025c04b0e41115658684a716ba11525d4c61d06e20d325d3c22f0a012cfe1b98b3e85770aec29a48838f0a220a5d1c55f173f0dcc155472b82621caa5cecab3153100ce01d80bf00652bc63af876109762bc202bc03b00ad2e5e09a8516918f08240858a7e84531b941a641518452098c2a741278e32049c1e581510e3104ae5848b0d0956129c09583d28907353c7378b491c8a120a3d2c5a30f4a231a4acc41306362562406c5a31de6203c75884d313fe20344c64805900a1a1a5c8c9530dcd2e3e5868a7b08f92e3650d8949140d04ee0408069145904be09d812f0e55168e2d18b8d16163d9455a8f668b47168c57f4b8d9eca136c7b347af9a9e35643d746b19b0a1ac25c4c25d059d2e0e2d98b830c4906f610a874e83772c344a986ec81d306ec0de80e88c4b18845c58624970f0dc41a643b38f1607f457f420796060ecc1038bb90e652e161478371069914d63a986e30c3a07a429a4b838a2e14d43af482b826220aa5c0cb0710322d0a4cecaff1aee360c4ce4b7d961a12cc22a4b79961a13444c74579961a13e42bc42db9cb20b6c72d498f961a263c24e4b219d562c82240cb4916ee322c2404b7786d22d7a5bac9ff1e1d151e58684d10a8d26de58489b70dfd05be0b8816e96e7201c1ea455f8abe012457c4b3f8092187218fc31f167e0c825b7c255058d2dae5a486df15f2072c525868296cf362c0fd8d8c96cb09ec5af4b6383fa357c6c68d69144d2d861aa8b7106a52d7e05a8354948b228c522835496b72c14233828b058d2d461c986e4969f0dcc1ab4b4b89022d2663a837118ed2d1e6b58d7f161d2d162398e5096872c1c48f85b90c692d063ee8b18967b0d9459dc0b506a52ce6429885505fd2cde17e809906312cce5848a1b0dfd263e5bd84a289031204075898f193d2776585882904ba2772597c54f176e143a54ac06100d20aba493c35d15290cde19b890f124d2cb65848301047a1472595c25d09b226fa594c32b01221e02593cb010f761baa592c09b06312c8e3438d951b512c860328ef8953f0ee403246c78d8e2a7a03dc30300f60c2a58fcb070b722c72096c14702591a1e44d868687ab226c1ea447b913611ea3efc89b0fbd0f1e44d83c68887226c22144839136120a228c89b08a12c765838a7d0bc5249e4938300889b24a42268b0289c73c1458584a51e1e138c4018ef90fee3bd42ed8f1e957f2bf42dc8abe80af02fc02b8720895b12b42588ac48187030c1804b1b864201dc18c4b15899a136c37646ef961a29f445186ee9627394c4c149c98cde2722588c5f50f761eca4b7c94d14b925967438e9f0fea293c3fe87a306a225bc01b86d50f423c7c78789ff09a6235e757882311831ae474948bf9b321ac435e88d68f5b017407c421b8436230445f82d68827104c3d683008f1b112c4b283a307951cde3c68afc8e532bec34c87370e512c3e6cb8d5f0f3d098644a82610e012bde585875917821dba1edcf0507b63c1a57acf171e32271c56a4af39cb2396c07282de95e30f2c09ac13515f92bbe585896308be2bb60628712818f031c1e94703960e23cc381496392c62c2a03ec07d03e516fe04780fa862316fc1884aeb88be2662574c7b50fa2158a573ca15146e2842572ce590bce396a571cb0508da2b8602e82c695bf1a8411045138a262c2a211c46f08462832289c46d0a252b7625d84b30dd91136225844d1612287457c4adb81360c6256cc6530ab2186a550caff15421e263c48778913736dc2928db4816f226c05b8ad71a5d02de05b8d4695af34e469d8d2716b6349256acf1713b23c62237c46f16090dee2fc837a95a72bf453e85b9026a1eec28b4ad18faa2c02567c94916112b3657c87b912e1144e58584cf0a251dce584877317661c32565cafb02d60f02564c5fd0bfe0bfa563cb0500ba0b1a562c1b703662c5a207c5af081d2b0e58c8789150a1d7a1c2c14707090df6585837d08da0974560cb7907e92afe57e8a7d0f92298a016c02d00ce069255ecd130f362be46a18d45037234942624ab98e7a268c558c36b16052abe467834c952709ec5494a9f845e0c3247ec7d70bea1eca406c0650e5b3aac75686b91d2620320f2caf90aae079229fc8fd0a7d19de57c872d0cee1c0254ccb0b0d4628ec3ac4a9787620f02381c81d110d07960f28702952b0d9c58b4a9386c20d5a0e2cf1b09b906f60de81c50a152a4653c847c8fa71f5c0e147c38fa61f0c6c58d8d1b0635dc5af8d74945f2c2453d85e093d3095418c49ad8bfa17fc1d547fb86e21d2a3fcce591cb61b0444e8b028d4b)))) (q (q (ReplayFast.packedGroup 6 0x2bf42dc8a7d0f76145c3af8b0b12a62bfc0e08b050b721eec53e8aff160609ec1628aff057a2b6a162c2b106d60d841a482bb0bea026c56d82c501ea08545214c09960a30fc581424d9b1636340fdc1fb0499283e0b3882a900f00cc5808afd0f762c3457f84d1160a201c1b885f501362b6c16280f5042a158a403c7bb0e95120610680f483ff0f54507880683f32c0c13d81f903fe120461048d99aee365458788d90cf92fee1ea880703fb362c6c6867d03fa07ec35a4bf79e1e25a44018ef91dea176c5fd44819b1636340fe81fb09c900ce5858afd00660c9a140c4a51e1d00ce57e8b0109020a0425d8a8d160a2c0c13d8b0d15fa1eec57c8c090bea158c10a87d515f62cd40198bf502ce05a452a8bf698131eec3a5428185022c124bdc3710a950a0657e85b916021eec3af851715f2120475b8d5f1b422c0c2248f530d7a3c9c13d8bd919160a041b885f5150e327c1b583610bc625ec77a85630eda3022140cafd0f761d2a019c44904f600cc59a8bf505022cc41e58c5982620bf260ec2ab0abe187221cc05f0871120657e8b0916021eec2dc83251ea6357c75b8e2f1a2626f405b87af176235b43e18da1078e1f845818f27160a3914360827b0fce120455e8baf1ad21ac46d6847b08e639447338b3f0fd230745d989010d0e36a4514876d0ac530fe2dc87bb04f62a4c355854b06ae0dc41b582ba96fb29545be4b21983e201a2ecc5a31d0e208c78b8f191d32134c21089c713fe176459089688e331c645bd83c892cb322c6898c3f0b2200144b24c579c5e2c0c5828e450d822f7246cc8d90b212f3e5e7861c824f04cc0934c1b938e2762604ce2f1a2626f405b87af176235b43e183c70fc203ac55e8baf1ad21ac46d6847b08e62c0c58286c10fca39147288e67167e1fa47828b0b1d262be46ba8a291b521a1c4808bb31d1a302474e8f171e321fd441189c7138a293c269852713fe1a0c4b4879f1df2201c60d4c319a262be457d8d27037230c262ace4d1875314e14786aa98a311bc4a486d6989f12ec2504c4d86660c02625c3ab0dad3126372834c988f36b423d474f8f761d3a616c33518592f66581804317b131163f788069887350c5d742a985520aaa5e1ca0917862812620c5f314192b3e2268449159e283261fcc8b1a262be42c886831196149a548cb0d12922a4261ec6b71a7530ee7318bb298732c3453e847c986f036407f4c35841a0f8a619cb0d1556185a154c2b9055130c62628590985f0a3c3554185831e0612616c32f162d25e677a8983167e3a2c7498e9d0fea293c7828b0b12f225f45d98ea51d4e0cec604891515e930ae04b83189853286c4a08a0a8d9f050c3674c2797e63c62612c6e50a95308e2c88d6a9843249c1584c1f8b221e7a316c50b0c591fe672c8e5b0ff2226458c43379d4a3a9c19d8336983b3c145858b091de6176c6044b9197222c3260dc3d500ca20244058bb4866f245419b4c198f3e2dca60bce6317663a1a60ac97917652f2653c8bc89667207c5994c138f761baa169cb05049e0b4c1664c11968e30421e2ce931b0622fc6d6847b08e635fc6ca87e51ca236a47338687167e38dc3f48e4d078930466028900981f2c04606c7d51485302e002852697fb27fc7a98bfc842f2bec10b8b0a98133a4c7468bfe8c5b0c8418e824f0c59301e53c8a70980b36a43434c038b2235ac6bf4c0186422c6c09040419606010416c82ae97ff3a743fa8823149e134c3fe89ff17fb3c3c5fdcf1f0f421e925fcce9d00ca1fd441184d309ae138a08cc119162d0ac61588b0297ef0bf4598c2550e7d0ace4808bb285630acc59882b08f2f1e5c1ea4bf5817a025c07a48898ffa27fc44487f685030e5c52a828100ad2fce20f842106011b262ac86c892b33c5c4ac8f18976b3a2474c872d176a3aaa5f8c6a114b92fbe0488a509093082c07c45698ad22c22335c66b0d2a0882415c1d3105515a654688488a8315042b4432794fa0c9a5f6c09b13e92fae3dc8afc95031a7c54046cd95162a1458c421b86d2286c54686cd06de16c459c821a97d32b24354482585fe171e2e3882497cf2c245f2c81f14362a342f04be38d8238b25f0c953155227825efc13309d92f76404880a97b7204c3bb427585aa09d42a74bd996060da41554bd7903a26225eacb0d14fa11f25e9cb3914211a0657e8a8d0d010ece6c583b31b190816102861a97a32c2c5558baa972f0f4c38c84bb172d1cc657c87310aae17c25e7c1e90c412f362dc814f951a053a5e5c5b9151a199c2f1881709a924067228b05160638bc360890093bf1a744b7440f8b92103a26ec4dd0f4921a62dc88688ce3247c40f86fc849b0ecc1804217849a19c414c82170d5925e67228b051c7239344bc41c59df23c7c78581c50f4917667528ea70676277c2ec4bc9903e178a4dbcb09103a26da3a0c8170bc51cee39d874106191d8e3b1862516052f066c58d94973f0d7409347638ec6157c3128b9f0c41012e45383268047008c0254bb783c2186a5d5cb0b17560bfa5cecb9d16152d763508b5c885b10b45804bb58b0239f25b5c6d5006d12ae25584af162d2d2625d8a8d079510b62168b4906e210ac1a64b4995fa1eec3a5498d89b206ec58549659a9e2daa2d1c5a312c9138e2d184e28d07353c5a48682930f168c4c649318b4624c24b4c5a312d1) (q (ReplayFast.packedGroup 6 0x1a2e1c588b688c3118457d4687928e1a842c4442980be10a22e4cbb5077115b601e8103036a014403a456197e613821eacc7b07a914ee2cb8c8289c31c6458444ab932a212458b4419912622443c14127820a041c4ca8127095610641ac44b5932a267a228c10313cd10fe57d87d10e51106e04a82fc85571a8415542c3858615da1d6c2b90d550bae3398bb8857b0ae472c428586ca0d4a01bc03716020a142378b0b0bee17e42cb86d68563014c08a80f885572bfc2e589ee850b2c0457e87bb0e95092e125873e833b140c3a440e59cb2396c072889f1e3d00de580803716162bf44aa895709aa067201bc03717aa2bf202bc28500ad053e0a78afc84d7172443e41d782d2059c17e41a193620f5201bcb03006e2c140a8c27b16ed00de23780371409015e0b48056806f00dc57e40db96162acc59787690d4220cc26a403b88361064180403796062c1413d8e450d8238bc68989bd016e1ebc5d8803b075a2ebc6b78c8b169630c46b5803708b611c459a8b011e0a2c2c01986b915f23c9c5f08f531d6e05441b885f518ba39f40d08b091dea112402082ab15f22c14581827b00662c0401b8b3502a2068477a8e450d8238bc68989bd016e1ebc5d8803b075a2ebc6b787c319162d2c6188d6b0d621f7c3f087e706e217d462e8e7d0ae2107c64f8eb71a4e06e435c846f0d7a036c5828b0304f60dc462e841f16162acc2fa83710b7228340eb826704d61d2434d84ff0caa0aa407c40db996a1a2c6ca8daf08f611cc7288e67167e3a2c3f88a4f16162be45848ef51cfa17d41b88eb717c23d4c2dc81b90d72344c7938a0d03ae099c3a488f31b42036a155caff1aee07e41068d7f0cfe067c6d08d5f08a10aa610a8a4283af2be45818b090892075c2dc8b0b09aa2164350885b165e12d427082eb14622a2c21f41a196062c1413d8371083e31743dd85b9151a178c40b84d50ce6145a0cfcc271e2d06763dd874a82a32c043dd874a81b7327c5858ab30d7a09ac34d85270d1636546d4868712022ecc7438e9f1d5e134c4ff89691df20194755880f18ae30d41ea8d75188900ee5818af90076010c5858369191100ee2378a0500762c12024cda1180900ee01b8471051e067c0d08b0316022c2c0198af900760aa457e403b96121124020803b06e217d433f80f901ea027402481a1033a2be448e8b090892025452a882b05fa321c41b813301b61a641aa404995fe1f5429d403b96122bf457c8b0308920a3c0ce87bb00761eec2dc8af9160611241478b0b08de0dac1b089e5175a01240e683ff0ada218442c883304ce1d240a884fe80770ac415582bd0076108457f8355017a295441585608d330d9c5cf464195fe2acc3ea86a28ac3190437244218faa1eca0fac1ed00e607d2154c28f16062c0458582a906e231745e5841f86d60d52154c46f00662c0458187bb006e2c2c57c8c7913322e8c50c83af16161f7438b85dd165d00de5828af916162c0c63c803700860da415442af8ac20aba01bc0371609085e6ca8804806f1a64581827b06e200dc1b58354806f2be45818b010d3209ec5858afb18f201041b885f518ba34946898c8b1696131464f89651b42085c55e8baf00661ae457e8be117963d4c5848ef51ad62bec71789bd016e1ebc5d88d6f0f860f1c3f086b11b5a11ec2398b030d821f9413d8c5d1cfa15c475b8f051e4e39147288e67167e3a2c3f88a4f15323abc26989ff1e1e200c3d18351092211d401b86d50f423c7c78b8f19082e107420f84210602231c543834d02ae249a54cce9f1d0e31945a6481196422d1a34ccb2715f9054658581510d32323c3b0479590221d221dbc7950d0d085e57d8b01161600cc2378aff0faa2a6410b895709aa316c57e421796162bec57f87d5076e2acc10b4bb99612286c40f85e08e0f1ccc5dc8706991f08e45974c8d95fe1a843bc47eb8b0e1faa644cb0308de281463c828f0555321e58284e50602092c16646198d3e1862642c2c301e9320e59c8bdb05fd1f2e48f8a1f0f95320627f8a6a913f227c32f4c7f91ee1d2263ec5910f3931ee6af89b08f971f2c37c4109821203e263acb091de631d263cc44d0892108c63bc941161131d62ed85a295332c2c559883312aa2a62351c6a30d5931ce1d68bae98e32af45d74c6f8ac62e6c3a54c6d9cca2eca635c5f50fae1d3a634c2150ac5319e2fa86a898cb1f54521403380662c046328b2b160925ae4bb896b1415319657f8b0508da303457d4c638faa290a5b1c88516c52c865908d94856b0da415a4c61851a0a1c59b4c5f95f6349c0dc848298bb0d841aa4c11943e1f2c1224b6389560d625a6cbb31aee30421e9c591000a2d8c0e543cd996a0454659435996120f4c5a683cc8407111c257836d04060d62093cb09020a041c09384ec8fa71eec26a874a82332b243e9403396162bf458087bb006625544ab84d50e9500ce019846f0dad045e659811702310a66441876b0ece0a6262dc7bb081530fe2cb86d6842f2bfc5858afb0faa1a8c10b4c2194fa2c32604c28f0699195e57e85b90cae1964561cac315f90cce1998af28c8b19143124b218d7a35da403cb2107a9197e78b8f190afe0b16210841f0cbd00ce5858af900662bfc403895303820b145828b0306d209ec15882bd15b50b164038b0115fa29f40198af90f7616e43af85171812) (ReplayFast.packedGroup 6 0x247c7828bb117463d4c77a8b091e4e28c43c2878715ca0ad437189e503d229246d08e4507890afe10a87d717ea2c8215acaff1aea344c4de80b71ade360c45f8afd1abe35a4514847b08e63bd45848f270bea327c7228e511cce36845ca412b960a11bc5808bb1179200f455a8471176a04ac57e41858f0e1e145858ab3114a247c2e189e516ba13a2095c27b10b22e8c584835706d627942af812b072e0e54612412b84f60d5c1b3835d16122be40958b4d158a06140c38131184906160b38c2482a72c2478283db07122e5a06ac5f90b8500f65da846f156a2be401e8b0508da2c2c15a8b03185e30a2068c5f5105500f601e8b03016a152a01ecab5007a11b4582403d96162ec45e480b5163a2ed45848af9040611bc5808b9f15fe2ad457e834d01a21f5c5828b3508b611c41d6828d057e03545bd8a55012e2f3425f832306720cd40a985ed079204cc18084ed0079035657f812b024e2c5c56282010416001c5e580fe81a32ec45e48b3b016a0d3458e8b0915f2080c2378bb5173e2ad45828b3508b611c414684ab0e4229540588bf501aa03440cc8184979b265458b820b01fd2f2e3c5809d1083210457f4bc9956a10b42368b04978336841e24a3194622bf25dacab508ce2c125d9c75f0a6a145a5d8cb0d156a2bfc57e8a7d175e2c2c2368b04975f2c3455581ba974729945024b9f94ca1b5a5cacafd1abe35a45148c051c6e2bfc6ba8d13137a02dc6b78d83117e311c3e6800b0f86126c72887e30fd23a4c35e8f0515f203944a38683196a32cc52581150c9e067c19983c496872eec5a14b939cce1fa246ccb730d7a2bf2072cf0501ca2c2a221c483088631b446c40e58a3a202444f8e9d0fea208c52784d309c627fc0328f0f0b92200c40580e50fed10b6216803696fb2c341c484cd0a452da657e87ef16d101d62158075126a00ca5b4c6bd16e52d8e1b8882b15f92d361438b30856b09ec02183ad05692cfe5c086c6965f13544154b21919e3122002c00511052c761af8352961f2bcc18d8ae495e30da45434acf9ad228a255ecbf505f92ad657f8afb16023032492cb051c8a1b0462a4837850e24922d7c91f0b5d1e0605a8b608b9f135459345af903e29e42e785af013a20dc3c088d2928f35d44a38afe9533393460b4781865a1e0223ac7bd0ac50d461a8847481fb024407e49dd93ba2c02117c22f15f928c62dc87bb15e1286625d8a7d08a91a5e57f87d50d2d23de47b883e822f045c65a48738f9a3942199c33315c901fe0ea807e845f16e43dd822e8d2f2bfc34b878510e515ee5ca857a8b6b16d463f4a0f996a16ec65948f78b6a23dc46949ef9c8a2c1471c851d1c9a38b43608c3a93db13444f6484585fe211433985e091b3227c2e48bf88d9f2bfc26881d30d9d20463ce8810816302c446c4777902e1dda260c8830ec911fe23f84c08133026418e43d387a62f02439c57b172a21ca2f7ca291809170e48f855313c916de2db85c30bdd279e57e87bb179927760758c9f13631eec361499981d613124b9ce6710f91a4e04a87228cdb2534336869304412596266849c928f2bf46af86bd183101d62158074925b38b428e48d9812e03f2093c12716111e3644f8bfe877f2d8c584407580ea2c120fcce9f1d5d01d657e803711b207e45808033077e2be201ec03d00e914763448c6d0897391440443bf88de11b457d86d709de1f2c6068aff123a112c584846d15f6303457f88490b721eec5b484ef07120a3c4298b2714861f4c1b88215044a0d541df851709760d6420189c30bd6048c08586c48897282450a8b09089611b457d88490b721eec1c48a43164e2e5c10a87d10fba0dc420189c30a0624b4584844b099e2da41c4878d0a4604c40ea88cf0e7e0d5417e812300b21b1433f81110a3924b625d84b3134524764d58b2691b307e458088d889fb075427e4901918e221246cc46f15fa286c36b8a0904e225343e9480d97261d220fccb0103f22bf43dd83710e9513f657f820d09f91ea62438ad307950f4e6bb8aff11b20f4c58741f99c5e368468989bd016e002c57c8033006e2c044808afd1abe35b43e184911aee360c2dc87bb15fe2c0c35c846f1e4e055c5828e4508da115c360827b03f22bec69287e7083e36644248d2f188e327c23980eb1ca2131473384df0fd235a46bf8d95180a38dc7268c3b113e1fc475b8c5d02a239f44b28e8715321e7c7578b7309a6315c3d4880d1ea6125c2438a7d159e1bac4d58b1d0a2e192c09a89730795203675784d31cfa203c7558065094a20344b48ef91dea179404d88ea92032c0401b8c0d15f611b458248fd8ece1d92207c5f7081d22de61e8d388e7734e439d8d3a85772c1c3a682ba8023004400789dc8fbf1f0447e466b92ae19aa24dc7df09350f1e1e3849a8fc31f7c3f04491878e1f821a8c351092111fe1a8847e8fd32cfc3f4489f967e3a3243ecb3f1d1511062208bb0816f02dc5d8447b9b5e11ea26fcd45175d136e26d8b0b156a137c57f45358e9a14d2434cb7d1619046608c8b0090c32fa4580485986e20d32424cc6716011d3e3a78b00906f2f24583482b98b62c023d7c32b09b2024c12e832282c305844964729851e216238ccc6b16011b561cb8a0e840713bc10146a3928e2fc234dc869160d06f61b881bc8d332cbc585420783d2081a211c44d0845))) (q (q (ReplayFast.packedGroup 6 0x310a1b5c05d041a2fb215ec7cf0ac50a8644e8b1882e70174233835705420a5c1a682d1086e02fc05e80df02e509261248378856b0a2c35542af8896202a155c4c9162d0a76264800885332a3442241ed95fe133c0a481ec84e71ee43a542019ad2289c60241e98f36310c48184de8237134429140119616133400840ed81da046c16841cd820216fa0cccb0b027e101c1fd418f8d2a19a20c4c05d09a230d404d89e90dc905ce0b982fc824f2c0c2ae8a2316721bf208cc7b900e9045e6af8d6910222bf206dc49f178e11f2058ca8d0ce616e43dd875a80eb1d2c5cd8562800f001c57e403d961a250c373403b98622d1a01ccd9508f5001e57f86bd1aea344c4de80b715f22ad40dc800700ea03cc3cd8c431ade360c6cc800b0f8a3684623849b022e38bc2398b03160a1b043f2846d1616116c59a803d00723adc277846f16020a3c137815718f201045ec8c8b0f76303438c87d314861d2c0588d271862327c4ab86a3042a0dc473e8b4715be2c24093867f0ae2301409a8f531c6e1384729803b17e61fbc06d8b730231054e546867311fa25ba093c4970f51045e55a800700ea13e401e803908de2c041378855160a11b45858c3f02ea1f4a03acaff007a2ad45868bbd175e2c2c2368b0480732bf42378ab5160a119c2368b0b15f200e4581812715fe1af46ba8d13137a02dc6af8d6d1b06366403a8da1188e2be455a81b901e61e6c6218d69145230143e680391c5e38dc589800b0f8a126c5828b030d821f943f48e5304f611bc580846708da2c2c523803d17463d4c7828f2717b21eec6068c31128e1a2461d889f1d6e02c473e811718ea16e43dd846708de0464546896b0a2d049e226844918ee282a08cc4671e4e11b44bc411791421f4a058cb0302a60dc462e403988de2ad4582846d1616119c57f8af9148e00f401c8b3508ce11bc0cc816902ce28141d18273169a046455e403980721134504403988de2c0455a8b0508da2c2c2338c291dea2c2457f86bd1aea344c4de80b71abe35b46c18d9900ea001c6d08c4715f206e4079879b188635a45148c050f9a002c3e2849b148e00f45d18f531e0a3c9c01c80d50f7616e46068eb709d230c474989471c722c4c72987e30fd227bc4bc878d1cfa3c5c78c88bb0966271c365851715aa04d4048832b0796122418e4039960a11bc5808ab508da2c2c2338c2916122bfc003807509de291c01e845b166a055c57c8a05016a0e8c1398b4d0232049c05887ad042a063c2b187bf0a4a00e462c818881e703ac38c8c9e8077292c01d811681cb1da45d2854e80eb00f455a8aff161a2ef4582846d175e2c2a01ec00715fe01d457e400795f22ad401e800701ca03cc582846d1616073458588a510aa165c21141cd960631e20c2c2230bc1049657f8ab3055503ce216846d1609039601e846f176a113450440338a8210e2003cbb5007a04945d8846f16022be455a81b91d2600cc582846d08e2001c1478b0b089a35d457f8afd1abe039435e8d13137a02dc6b68d831b32002c3e28f2715f211242238b031c5a2e7c6298c090fc23d4c6458e4506e23adc48f8b4b017a02fc6d0882b13ca1e6c52a8c470faa1f5c4328c430e4211cc6938c31193e1f9408b8e510fde2d1c73388050fd223d422140e59612250454689b7170a1aac1ab83730f7616e45d94007956a2c142368b0b17622ed4019803d089a0494793846f16022be45d18a0b12822c2422484471d6e38b458183a308da2c2c4a08b090e423bd44ab82731ea611c459a8e9315f206e46ba8aff1a262bf46af86bd022e039457f8b3b016a26541af84ab179a2c5c56287d7013a03cc1008185000d03966458b4b0f36310c6b48a29165e26f405b8d6d1b06366423d847300161f143f08e451ca21f8c3ea87d71a4e327c1db8797130638dc3f480e4830b1e2c4204153960622f445c8361183904ae0bf8679098100f62378b0115fe2bf401e87bb0b7204ac546875f0a2e2f245da8ab5160a11b4585894102a62c2c4a08afd0b721eec546875f13ce247c614828f041e2ea42ac82991055054e581827b12f6152c0a9818b05322d8a0a9c53506e60d5a095cbc9025609bc147803d08de2c0455a8af915fa1eec2dc8b0508da21640a981cd15fe2c2c55988a504de21540c28b391756238c64641cd96060d5c157836b053a27945d681cd0569054e095828f007a2bf42dc8b010f762f2442c876304de0d5c1b989e503d2073415e812b051e2bf458087bb17622c1442c8ab5166a2bfc5848153072e0e5415f840a82a72ed40958e4508de2c045d88bc9173e3d4c01e8afd0f760a3c58288590b722be455a81b91a26322c5a5879b18862bfc6ba89bd016e35bc6c188bf1abe35a4514847b06ae0dcc4f2886f0ec607a4432846d1616002c3e1849b02a61af475b8ef51e4e28c43c3857f17810af6581855f056b1ca41ff83bb10b504ae01e812b16062ad4582846d16162f245da846f16022bf406a82b509d2291a15ac46f16022ed45e4803d156a2c14236812b16062bf475b8af90372344c6458b4b0f36310c7168b3517622e8c7a98b0915fe0eb41cb8395078a216415e82b4878b0afc41543ad88de2c045da8bc9007a2ad4582846d02562c0c57e8eb71c5a2be40dc8d1319162d2c3cd8c4315fe35d44de80b71ade360c45f8d5f1ad21af400587c30fc2) (ReplayFast.packedGroup 6 0x25ae1458b048deb2c1414586f4928f0154284423991ca08e24a2caf90f9225c237ac467158d1306337898a847322ac580823915f214a4260823915f227cc1b88f2705062912260cb030a3e19bc57e42399602290c37a8afb04723c9c0b584c0907b017433f44c1960a0a2c2608b048ec32c241c388850a5d1bd65808c62810b2c1c1b280850605159e5c586f486f706d43b042d590aa0dea11cc239160217e43a587bb15f908e611c8b031616254c4518b07177e14dc56f8567160908e611c8b010bf21d2c3dd8afc84732c2c4a988a3160e2efc29b86a1160a08842b38b0b12a62efc29b86a10eba3c9c45588ad17a2088411c8135147228d44ed8945173a0b5427c842f084a10cc0dd84bb12da0bbc1e889c516022c141458afb148608543e7805d111a251a16acb01160a0a2c57d8a430db6085441e805d169e0b522b3c3611e4e0a2c1ab81351e4e13e421784250376159c57e42d5928e09de13b82d50e69251e57d85750b4a0c6c364c30d0bce1b222c1c58313a12516793885513e22f42068c0d11601248658087bb00e923fe47f8b0a85cb0b9450443b7876e18865ab81a48c3f1eec30f86210ab216cc41f490b86e20d52449c36516bd130657d82150fae1a3402e85a511261302021ca1d14362be40218b028aff2c14236805d0afe2b8a0f4c1e918e1177e57c87c10bbd01fe042807e920b097c163422d84ae08b2481cb0b105223fe128851291fb3a7c3fa8a4f0ffa1e8c1a88b6b0f42238e78f8f0f13fe134c2c08eae918b134418c48bd842a290a45dca1b140d22e658085f5164d0fce57683f28b0b255c51d8584913b23fc4828b1891332c2c26789ba807b13b4023803c91272c1422f8257058d0b7658582dd060101ae585825d15dd00d6035803490df2bec2f68301027e06a22e1c67b145d0ea609e85c2835706c409e81aa81fb040407e407b80f60ea2432c2ff104219cc461485b95c22c12422c7d10fba140a420c69f11850e461c88b0c904b13444df4811960a11bc1d882c70aff2db416442e5978a281a119c233102109de13b82e50eb90f0e2bf88910785106657e875f08321b1a408c27f166101c60408071063907a63428afb1a4e34bc0f4480d9ad226746c288be86570a3c1a640af8656024408080ae90170dc41a648058b72247c46947ef92422ac23f2c4d906451efe17e86e500b219fa3d6cb0504ba2b8c04b88ce8de7097458d452596662c220c1c28f04f62e345814045826a149402286f303050e761ce839b01751ea678f87a58f421e923d3c4f90c2d113e57f87d7089d1e3633988c48eef025c528403b807611ea31ec10117dd06866bb81a089030254240444787460e245dc41cb9a7234ec0e58af90dbe2bec485844683df027431e80f4819b033406281ee8ec7270458640cb9556136c57f809b01e1030606080cb03dd1d860e385f08df717ac44280510416044407c46db85162e1a28cc0170032006c28c4005851600122bfc78311260f0a2bec2df04a20b221c8c4cf0a45001636d857d15fa001408c8390800b2bf43dc874b0afa2c3457e800514fa1ee41b881190ac6085402e83e3175e2bfa002cafd0f7200143a542dd8bd600f61288712800b2c2c57e87b90db600f41b882dd0bea16e402e86fb0afa2c3457e876106e217d402e86db0afa2bf461a8aff0bf22c343dc89a10cde1c342bf83e50caa00123b0c9ab17a91bee1c98b0308761c341248a9500e217ac3408b968727247c2ae861a85bb0dc416e8afd0f722e6c2b142e9961a29e4174439187220e4a150c8990541123e2ae85f084e32c0c48f855d091e204c138448f8f82135411286fa84e309c437e42dd9616017436d84670d562d7c27884f706be09742bf848f05a20b7425542e9904211f215ac4f905690b7e17482de8a7713a429d40b3818a02cc27040c7818e0f2a3adc50715bd15f627c87c10af91c3602e8c6901f11b862c980ef058d0ede10a83b68db72bf43dc8b090b721a02365c7d70f651a5604880f68cd3084c00445c382d616fe2f681ae8a831ee433d87008a6b08343704261928a1dda0b9c25f158d0386130870c807b0a2c29a805d007a03841d1817315fa1ee41c98617161219ec3fd87610ac630d43b58afe872701741d1838707262c2c37286e7186a2bfa29acafd0f7201d207fc05d0136083437280fe81db2c3453e80da807b00f4076805d186a0dc401340ed82322bf201ec173161a2bfc01e853501da254c37345298f82112a076c17315222c24585825d08ce14a402e82d101da1f04521874b042a0dc42a0453582322bf201ec173161a2bfc2338bbd007a14d402e80ed0afe2aac0dd457f80ba119c585852904ba0b443e087fb148608542a0457d90b21d2a2a0c67f0db603e229ac173161a22a457f87a70bfe14d42838c328a6b119c0b98b0d15fe2ef401e852911461e9c4d68b0b04ba119c58a8713180201541ef403d82e6119c584803d1616097456344c18dca19fa012caad004a083457f449f94da2c32225c4d50e95111e0df8300888701542c944378dca0d52216ca6f16190dde05d8354849331a407a42479606247c17c8123048e09241bb417385162bf427c86ab069a0dc442f8b0302e603841d38c2487b7083428d43c98e921d5c2b243c58afa13fc40643bb89d220921dbc14b0e2e0f021d6c7b90ac507a60f483799162)) (q (ReplayFast.packedGroup 6 0x19c45814a299672281a206c28f04f61032388c47100111bfe37f8ba10e2102260448b0c941711bc54b489d913a3a9a094cb0504f604a233ecb670d6a19f24fdca3b1409148648f85208e87292c3a18c0b039527c6226843b141927be25d84b30b8d27ae77a89fe93cb17b4284483995f606d44a345c5846e2d321dac5070da5092e5858839076a1712118c23104951e3e5318afc8d4b154c53a441195fe0524352440d98522c0a023c047081a10444ca46b79a7634e46c58d8d07661e3c35b49db89f20a2c40589da8b432c042d049db96022bf43dd86ea8f5303cc61844539e1e1ffc3d444019616114c20081aa93af1f6c10a87d507c62bfa4e8ca5505fa271e11a8b3093832c043dd874a93772c241c4888507a121b6451886d160d16de44184ff0b6e0c324dcc9d71609182e4aa860a93632c045f58074934f254c51d8a0c81cb0394585459d95fa357c5674089929202221a0c59d00060d02225cb010895261657e8a7d0b721d7a4c1c90914b11c8e4108b8e85d313a46404295961a229c1744023852a008a044ca7b0b8d020e04180890e4517562ea884a92e30eac586422780a203e20c2c2270309170e51585c292d717e42fb882092cb0d6c5b045b395fa16cc4d3472b85160d3236ec2fd0dba1caa3c9c79305f92476582825d15c5241678289931e0d211e584867b143a211a47dcb0d09660e241c848e39616133c1c48a3c9187261418047f79d0e3a7c3fa8a4f0ffa238c3fb45c38b862c22369caa90da522ae032889b8b023aaa32ecb0d1292197244bcaad11462524603489196120e24425487784ba0c8a425cb09060217ac4c148418756234241dc4d9166d20de0028af8835f083402e81ae90632c2421e85d48e6b16b431245679606159c39a44bf86e22d82155c4bf055520b602682fc8f232c344d08bd48cf32c3429b860487bf25ac1ef443f91361a0c57c43e187c210fc5a046318aba1f04313426396122bf454686790c62098c4254441888234e405b89bd1a2634445ac8d3a8abf136c55b43ff9606157c1ff45af915216ba10dc21b160d0aee3aa82ba8d931b24581477d82c621021e2c3c5160d1d6e0b1875a8e67318c580427184e22be2294c529160100960128afa8e132cbc580411b82362c32095c1970255173e2e78b0081972aa406541838516060a08cc11916011c064d88b0084d7229413545b58b6a2c1a376c965161911d623a8b008cb32474580464d8fae2c42321cc0d1601182e4508bda8c07228c5f045c7961a1bb45df847c8b4b290457f422d84f208b2057c087015d15ee57f857b0ef907be10a81ee8b330a3441d407580ea2c0229fca77182114d61cf8836881f2294207452f914a171a1a0c3411d4914560b68179161a2aa42cc44dd8036005c0e5401d804200740e5446996021eec03a44259616111c04f40e78a160c7a055cae9160100a6073802901550fe636c8b0a87b70b3c01882c68703026c1de437f92922e3a0c0c18115f10d0e26d864284e72c04139430984e62c02166c46f141904a62728b05059a2cd416740db81b62c3206fcafd02522be406f84c2860b0dc437540df8252037c4b88b03115608e457c8a2312c219bc28a87090e021ee4580412982520dc45938afc8473173c58041299e4e2c1458088a3160e0a2c06f8971160608e457f88ad177e22ac5b0834d06c60d6c27b84f9085e109409489eb14762c2c52186ed042a1c543ed871b060a29ec57e430585aa2c242ea88c3026a14bc3b084051386231c1a141299e4e2c14145834d09f210ac212842f09ee228c5838b6106b60d8c4b8823901be2c0445588ad16062bfc5df830513f61bb452182150fb604a45df8b0505160d3427c86ed14f62bf2094c4bb1672215479389fb160a0a2c584837f00a604a42ea87af165904a658585850d3e210412f850f026a0b3c297812917e61074184437f920a164c16385770cfe1614077806907010c167938b0505160d34212842f09f22d841b988a312e208e4583889301be2bfc1828afc868704441804309918e2c5a182cb0114861f6c3ee87d1042a22ac4568b0311462efc48e85cf164e284457386ed02c6182c34888e109762c0c50f8a1b02c61eec18285b30a7e1934184861a860b0fe45818b070baa0c145848b03112223ec39c86030cb21ccc4e183da860b0c34001855915b2194c44b8b2d0e660dfc39c824106860c121fccb0b0b0a2104418875715b20c321edc24106b10c2643b873884ef3c6c7a884dc83572c2c3898b5507f1038e145889281bf25c4581823915fe22b47938afb16021e440b5882d1e4e2bec3c8816b160a119c1458971160608e457f88a3177e2704106805d0a6a0f6c0d58acb1616052c0b984690dea16943ac875d063620f404789db13e21b9407b80df01c601e409d830906e60d2413b886b0d9226e4584482d92a62c2c1d58f2713560b5441689ba938b0e3c43549c196022bf43dd80748fd71b74435422b95f2288c2ae822a8f232be458087c104722bfc57d820d1e4e2c141458791086601d43fd883d00ba16923c8caf916021f047938b05051621643a544298f221fac21444c195f2288c26049bb80be146a3a2c7450be126de1b1835b1589262e1b1835b1109260e11e835886833a9c19d834092f305ac57c45858b0a2c2a4b8cf2705062c0457e87bb0ff629124b6ca7b0dd9) (ReplayFast.packedGroup 6 0x2c040468b0301462c2c025874b0f762bf2051cb0504f62cac48e8aff163a2bea046cb05163e228c54b8a1714be29944548b9f08de0c641d886d911b22bec16383130146029c046813713422ce45368839140e11341e783011626035457e4319960a2c2c2668b2b04ba2bfc18c809d0f5a2bec3ea86ad02961a741cc85fa879f2c1412783cf0591216e048807101ed0b1e57d8bf5160a233c42d82550f7e1b9416380f88f5b2c2c58280110f592c7e10a8a42957f00c41804a9788d22bf21ccc389073229b45844a4595fa11a2357cb2b1615068635781a0942f2be44538a1716022afc26a4a1795f227ca4f2c7b90e9524f657f8c8d0eaa2b7a19ec1db176d03be58385ed047a03bc19e8345061523661d8846f15f606945ab8a0a876f2bec10a814b076d21ae3ea8a42906f1b54467472d84f63172162c2c506191c46435883680f72c245818b07047e01ea383c2130e211ad659c88d08d07234458141a191b20682287c05d09011326147889288471c1c58143d1942e1b42061c4f9122d012e06183710d06012c2fa85f70bf22e6426a84c90d42254c1898b0500ba273c38688bd049220f45fa809d034e1eb44678779069a125c2438afd0d42088409a83130d4624f43c38b0915f20b1c237842307a2143a264cb1d15f50f4660d83d0858f2c1416382cb04aa068c0b482fc8013084c26484f500110a6e277836306a50a5e13d8c5c818f292c1e686b50a4d012e5828a9700ba2914237872d12a628ec025817702f22ce4468859b089a175c06382c9058e2be41468b0900ba0dc42fa88bd107a2fd44678a5502ce04c41e789e4818f2be402e800106e2093c2fa88bd107a2fd42f681d70a11012e5818a97148a11bc582805d0d060dc413d854b150e164c62e85f5173222f424b848705360a5c583870d107a012c06382ca952f1a0c57d87d5148529160bb817906e229141478b3904de099c1aa8b0306e6317458f8afc948b1cb44a98a0493a70dcc1a9446588ca0022396c4f906e21cac58246dd901e1cb2341c683160905be0b786dc8d0717d4341837115fe273c57d80c30bee17e42838a9710b213e436c8b0318ba291458389e115f91a0e1b88aff139e2bec26880c30d060dc427c872a8d07254c36c89fb16060a3c62e8adb160e2cac12f8585041e278457e40c386e22aac57f85f5160a273c57d8a97018613e41a640c386e22aac57f8aa90bea2c144e78afb0136136c0788bc713f62754521821513a607cc1de86830185273e02e8c349193031c18041c795f6071c464462195f611b40a489cf041a017431048c995f608344644b2f9d260ee22fdc4cd0bf5226e73f8b07101e226a153cb030ab2081c30d42a3854e0a8c5cb4031806201a42bb480998da39144044b2d88d600224e7cafb00ba11b44e749d5851e1264580880b13aa1d2a590cb01170e1eec3a546479616095c289433f940e0a3c1ec433d867e0cf456246238c8e188a58ec7d5148528561b881c2942328d450a8a10962702d431e4b11851e0d5239bc1970e6d2bb658688a3085929d631083c094df2c043dd8afc9177391458281e30fce2f8c23944eb851e09ec45d8b02874f233c21b43a5961a13e427583a5074e10c4624445393fe114a1ecc3d9160927e653a8b0281df2b1c07785928aeb2c1437a828b00ba03bc2ba4289960a095414482c693bb288c58148c595f6349436f8aca913b20346234595943620542ca47e382d627e214ec47105391a0e57f809314de07ca025ca79009519f651d8a10884f0a3c2268427140d16761ed8300898b164441a4405913a3a92128cb0b04a210140d541e38fc6391472841d99abe203208bc1d9193e03ac6388117186213140f18b04898b34942628c0e8403103c29d41e395fa076464f80eb18e22c0408b8c3100ba344c57c87bb03c602d42cc8049050e0d5406c870c83c7322c3418cb51966292c1e6865504021f5448d81dd1b42167460241dd83ba078c07a420195fe19f410041d983b22c043eb85f515fa1eec20541d995fa23140ec8b010bea2bf43dd87db0815076657f8c7318622c1457d8b4b191636846028d5f1ad207641068aed00ba02d461b8b5e918b045c6388c7313b9164604d82551189131657e8d1315f231c426282010d6e1642577cb4b09892b86570874895db074c0ea88ce82571eec2dc8a8d02552ba606c80f895c309045a44acf98e227724e7cafb0292273a100cd771abe368410043d387a63012509cb2715f901265678048832306445094ad594960f346268526959f20d42ce4acb9a5e310a513cda1188d07660f181d91aee362c51346ff8dfe2c2208bc1171b423012275c4f909d51e0e3ec8782956f233c4494129803e00840944ab5849e2c12558c01f0042006c58484b311212a5e145827b16062a564a986d8931f2c3427c898e896b082425a476f89662c344a989ee8ebb2c2c3ae8bc50edd0ade581855d056d0046585846d00212a466c18d98891f288c2474a6f80e6022c18e440d85161032536cb391719298e09b81ac8c4f16e43134a5980be0a3c12e846d058d073e14581ce94632874506481b961229e429246d38da62c3230acb0504ae2b8a309ca3115f5159e40d85668b671eec2d945e58c2a184c2f24a4995f60174520cafb028a28c623683c09187154c3384443960a13942368443118528be2078baa8ce3))))) (q (q (q (ReplayFast.packedGroup 6 0x32459d47f7939a01e20d8c1b114c51dd62f6869580f21a52279cc3b09e51dc63fe8a028dcf22a4076461d8a0e1b9a2bfcd5f183d13ce5838e7f0fed12c63ba877115ed078658283b50c2500ce0cd86f70065076e0f081db0c4d12b6582825d0afd03260648ae888cb30ec59784d30c390ffe3eb81f486172c344a188be821b12c40d981b7021a12b415584f308c90436048810d01ed08fe583823f09660c2a019c03307fd0f0e3ec83c295cb2c1412e857e8a8b029417e43f182d615121f4c3e907e220fa56bc37104912b3e7a9804b1ea12afe58288cf0595019e13d8b0480c30f340fe402f805e019c2bb402b805601842bb46159a4a2bec45987990c2929c630b808d14e1260633f8abe8da31b44580434186823be243ec973130221f2501ca030f49114e6bf882e811f293c269845280fb2bfc047807c958b131c25e8b16957b172430e4a978d723a4c74c41f3842a1f540f947238e462c322e6cb0b07121732190c2ab06411cd63dd873495231d6c6b0880c93732c1414589b88eef08a43728777119d189e3dd862688ab12cc22a45b38b662bf2544c2ff15bd1cae27c872a80fb01f407d407b96062c2458384b306c201ea53ac37306c2178a536ce390d11226e3ec874e8dbb1b7444d4a658ea6307c52588b68b4b1dec2d283b70ef1297e26686f2949b2b9458186c1160928c65798b0493d72c14145891c93b710043f4499b890e1aaa4b1cb0b080f101c4b148c589be2314689403f86d200fa4b1c14107e924c612e84d9164922d604d8876900f201c3f2c6890a3a21f474387e4916734944ed47e59e0e23f4459445d90fa10067228e4c87c727ac498406380c600ac0d241ab81360ef20aac05907c5024e1458b0b04ba0e1c0d580930bd6117c1ed4093916a2c2c22e828b01260e1c12e84010fca05541b88b2715f90556463834d06aa05544cd48b588d22bf230acc2312ce1a12113c17502ee14a2009cb05002a004c46786148207040c11342cb88de28ec0d182ca8d070a3c13d86828c970aa45fa44df8c96310c26f8ad715dd22ce73e8b071e0e168a41fca7515f520be6af8afd16461e7c35e8d77183d1d1627c8a308da3012c37545ad861a20fc5eb403f807e21322adc55b0e89009e0138b0108662dc43688b0715fa04643dc87fb0a560854369882f0ad616b459c46d3960a2bec41e89b88da3009c5808b0512a613e40028afb105e215457e856b0f211876032854c868301941a08eaa8b07310c45880ea8a9b12945fb89868a7b14dc36943098036093c07342ef84f63172013c02706e21c1457e4027960a0bbc5118953140e0a3c50689a715f60cd40138ac7076222f418a80f485df288c4d38afb160a0bbc18489cf004f2c042fa802686130dc43828afc85df0c245118953140e2154147859b0da228344d38aff16020bbc1b885a085df2aac5838b0512a62bec511833518ba0d541b987c10aba1f7c3868ac7076222f448e85290e96097c2c9867f02ea063c34386a100961d74034853d11662c245d78bf30a9a0bbc2c188b48b5b1ee43fd897f06aa0dcc2ae85ad073717dc30e43099446269c57d8b0516022bf43dc8119061229f43fd804b175e273c57f433588de119c50642578736095c4b141ab9616117c0d5432f8bda0cbc19a8ac48e8f2c1c54687469467133412e8c2a8a83150457c4a0b8f3626724fbc14507e230ac17e49e580ba03d2183c83516022bfc3ea86ac80f30c1c42880790601278e6bf803881d703ac62184df15ae26624edc9791a5e137c4628d1313311a6e583881f151a2d0c34d49d192f2227618c8c9e8f631ec444e49c78efa1e6c3e1875b13b526363be879b0f8626744ed403d807a2c2a208c411161511e64bc847890fb39a443e489f9cd2227a3f4ce690fd11f36733889e83c71f340f149778f9a394a239c47303c511ee6cb847a8f3f365c6024441888235b23cec4411add002e220800a816f02dc6b6479b816e35ba3bec0b7001510fe21f879c8ea710fc3cf4685887e35aa325cb4b0f350f865a5868481d703ac3cd43d987c22bea10dc36504350f1e0c683c680a3014457d433f8c960cfa15dc75305750ed65a98b0507b205144674233876a2c320cac013046506460ca8190875b0eb4580427f84fe27420bcc1790ef90b1e1638b008147134405148d994762362275c28b09d51f8e3f18afa8a431484581496d9476282a45fc96d161909e613c89c68e6f2a244fb45c38b862c2214ac17705290dfe1bf8b0c8d3b1a74586470593ca2c02188c8a5062116562ca8b028ceb2b3c6394023817e008a305c8530c150986450826082ff05fc39b45fb94460b921e3c9130cea1c12163c5f913c507a62fa8c9e81e73684693844115fe35d416380f3078e07a42fd4839935a293201dcd27088231cc6b7883915fe35d43ad89770076126a3d4cd27088231cc41c8da1078e311c4c687a9117d285e4568a32913b1f0c44e49db988e0f1a44ec89d078d17ee2fd8c46931b35bc4ce497981d61a124bbc0eb0c9a327a45fcd6f1ad61ac23adcaff1aea1af4548466f82ea19bc3ad4839801635bc3e147638a6e265a34ec9530ec517ee6b78d83117d0e6658083198fae0342163cd7515fe002c3e287c30d7a35846b64169800a25e209bcef312ee3bd2051c4db1319023604689db16090146331805102ce05a455e408d9146) (q (ReplayFast.packedGroup 6 0x2be40f281db052500ee58380ef0d461f4c2eb803a81df2fd4149403b9606019c62e40338c7e00cc58480290e3a08543dd805f047e00ec58684f9057e068c58384b309ea13bc27c8bf50ff61d2c33f85f90bee165c36b846f01de2c1428482f503ad068e0148033047e00ec586871d00be068a047ce451c7230544ed8e4d113e3a743fa88d7011d068e3e584f9057e13d4277821517ea1eec3fd83270e9603e40f7867f15fe17e42fb87cf0fb2165c36b846f146a0edc5828aa116320d2c0d181670596075a0d1c46f157e198c0d1850906260c040db81b3065e14ec55a83208597233c5b742bf95f2130414eca230a52214c172427f90a2198c0d18695060100ee02f871d005200cc11f827f160e160473f8d27193e25e469785830f3a009c57c81b91a26266461186b112a614fc10a8bf51dea3adc3dd87fb064e07bc33f8aff1aea00ec35e87cf0fb22aac6bf803903c23c145828e4511760bbc2b88e2d168a0a747a88baf0d3a29cc49e87f912e61fc4527874b1c8a08542fc84d50a6e36840008e930bde075c74e8e3713723abc7268f2708c90a76025874a84ff1eec0868aff064d08fe02f821517ea08fc58580330f76078211fc293161908ae2cd8528806718fc019407b925e2e5a019cb03161200a438e8d27042a017c5fa8b05095a09ec5858b7700662c14581827b095a2c2c02f87bb0ff60c9c62e8aff021a2c1a019cb0d1ea613e427784f51e4e00cc224805714aa09fc03d831302ce06c400140339c8a2c0c58286c11c5e002c64f89791a5e160c3ce87c31b4212443f3827b05a612b47828ef516123adc3dd8af91a2216844cc87fb064e242c07c867f18ba1d6c1ae81cb160e39f46238c230ae22d142f78973056608ac2d140038b7213e402f8b03160a09ec16987bb0ff61f4c07c867f083e25541658301141a000c08a80330c3508ae2c68111033d087e2f581130df504360848b90805318fc0144051829211b441f402980be085438e8029160e087c02881bf045604345fa8b0d0526286c3dd82e5170a1d2a086cb05161a2fd40b589b916b60fc439587e3021a095405f85450bd108ae0288b0503062c820dfcaf90cf6147a028c23f1c5a1c74693800b193e25e469785830f3a1f0c02f821517ea087c0148b071cfe3adc3dd8b091dea01445868f5312b612cc5858f05160a391414e82f504b60afc007839710d2012439081d90152029471b87e1144e0f040d6897708ba393423984670fd23c9c0df81b1036a26dc4288774837f2be4115855d144617c41bd855b037e197c58784f2814f149c5b4405180be08545fa821f0f762c140f08b0b12a60f7c57c805102ce233c1a140518e3a1eec014821f03c22c2c4a982f300be08545fa8b09160a0f7c57c83e5064e0d0c36b8aff051e0a1c467846f11b22ebc1728051026206c405384bb12520f3c18080910cfe03dc1a387f687cb2c144dc828b0cfe02fc3f543df86860e0e145868283c32c1402f82150e3a0f7c52c81e115f21bac4d588d080f326dc03c434390161d2a193c09b15ae1d2a179c05f042a1eec17942f5872a1712179cbf50526012c3a541e197ea078400981d685272c142308b0a84b72bfc36786e511b908fe0148b0715262c1210fc029160e2c0c5498b0483372be45838131047e209c2854029948a00a43dd874a8213023419340298336042410a805f06e2237457f8b91181200a450d82e50e562c12014c19b0f96017c10a837111ba2bfc3e787d9021217e42fb85971722302450885a7139a322c38e80f30a9638b46d08d27193e25e469785830f3a1d6c6238473069a1af46ba80f50cfe07bc07c891f17ea16e475b87bb16123bd46af8ac3043e10c41cb802904b5087e32b8d6915b232d41c985ef08722be46898e370b0e06e462f897713b624dc5b48383043e24b444f8e890fe23a7c52788d709a62bfc5c8804b161212ec11d8f0515f217e42fb8597159e08542538343065224f42e484d500ca00042a681d713723c9a12dcabf0dad08ee2668389094d087e2dc86c71586106440c89091306201447082f483372c0c2a5819a83b72a344a0867b143a1d943c385ac83371eec3a541098b721c7410a805f1616189c48f8109173618bc3eb863115fe2be40a4883f08da2c12084cb0b042a017c5fa85cd04b6189c48f805f0e3a2c2c0848a1b0476076c40f8a8d0f76252421a8a7104ca0bcc214812b112e1dac2d783e50ce62ce4338821f03360a4a214c71d085117365868b0508c3247400888ce85272684535425b895a2c2a11dc21517ea17e42fb85f3067e1184149880a8213017c3dd82150e3a189c584810915f23bd4585823b04b61d2a21ac21500be1b8c0648b3a84b7349c0058c9f12f234bc2c1879d0f862be40dc8d131332308c3588e2d0fc22c2c2a18eb7042a0dc446e867f1b422bfc6ba85ef188e1af40f18e3712ee276c12d821506e2237457f87bb14fa26ac538876b1309096e5868f5312b613342e6834d1cfa17b42c58d5f086a201a11dcb0917ea16e43dd854b04b6015c22481d705fa213c2c58131036206d411d8301012227d407b810f0c4904263138b0b042a017c511810906e203d450187ad1619280e4d583df067d189e58584ad1605152e1b8854a88bb25dc22e42d78a6e08ca076cb0d134203b2084c55d123e217c31380b50211087e10f82d6939b) (ReplayFast.packedGroup 6 0x2c345828aff00322be41be8599181e017405a80fd040600247828d13137a327c0758da1138e1e6c3ad8c47117639140dc8d271332308c2f788731c5a38dc4ed8eb70d7a35d47a98f271d263bd46af8c1f16e630542f4808f06fe3c5c78c8417033e2cf420e856d05c213d4255432f96123bcc4a085db151a1494197808f16e6357c60f4253816a1eec147825301b21c3200ccb031d6e2bfc1be8c0f0f76368400c86a3074e2ce42fb874a874f368457f8c0f16060df475b801914362504503401999162c0c48f8153161a391468989bd193e03ac3cd875b188e2be40dc8d271332308c2f788730b721eec4e388bb160a017457f8d751ea63c9c7498ef50032005c5258a5f01222da4782808f0cbe2f3c1b882488033054c5868d2715f22c1400c8f05123a0ed4146800880333bd468989bd193e03ac4e3879b0eb6311c45d8e4515f206e44cc8c230bde21cc7168e3713b6054c7a98f271d260e9c2c087ed149e006464f8d1313322bfc35e8d7515f206e45b98d5f183d006660a85e9011e3a740cf88230032134c5ee8abc86fb054c1498b0c865f3c14482840d1239002623684cd146624fc009800913ee0cbc1be43a79c5a38dc64f8d7515fe3a4c73e80ef1d3a0dfc3f9892d149e2da465a83a719650ed658684ef095e08ea1a1cef3161225641a143a7879a19540cf834286ff3a4c74e87f3149e39f42ec8b0686fb075c0d44343866e1dc20b2c78b02c9054e58281530f7601d402e8326867f166417a86d5106a16c2094c24f02510cb626c825d137d094e05a835482a72bfc5828153065a094c5858153160a01741638705044e0eac1b8833f05de2772196c10d160e254c3dc86830686009c3fd82ef16050bc616a884084a7054c3dc8b0515fe2c1c53e870516161f7c02e861d1612097423689ab06e21a0c5388b150e1a0b4443d837d027e04ea0a9caff02a6094c584830b0f76012c3a5425395fe054c0868b071d6e16047498e7f1b42344c4de864318e61e6c3ad8c470f522be40dc8d270e32327c4cc8c230bde078c2b887ed160a1af46ba8f2704a60dc40258acf05de0c2c7168ef501de38dc5278e9d1d5e134c4ff89691df201941dc892d16e6357c60f42538f761baa0cdcb0705ea017457c827b08920d8421b81b10335054e0a989ab0f761baa0a9c37f15fe2c1458587bb00ba094c585825d14fa29c458a887b18560cb4178815316161a2c1be8145074d054e58483b506e2054c1778a6b16050ed63dd874a84a739fc1da837f0b023a4c6d08d13137a2bfc3218c730f361d6c62387a915f206e46938719193e266461185ef03c615c43f68b051d6e2c2c3dd8f270a861bac1b882ef1c5a03bc74e8eaf09a6135c12984db099a19741f143b596121d2c1b882ef1606286c19f425396161a2c594825d08da30ac129837d03ae21bc0a288cf10590dfe1bf89ab0c3d0dfe58387bb15fe0ed4584837f02a61d2a1bfc3b516120a4c1bf41538b721eec2fc89a102a6158a1dacb0714fa2c14585825d162a30ac02e83b506f9189658583890cb5187e3dd874a857b1ed415e43e39ea20f8a30eca1d12920cfa0bfcd8d02fe362a00cc017003228c22f8c2150a550c2e5868aab06150de61bc84de8bd338b44968689113d053627981ef0299138e5258332894b3d4c5838b2f00ca1294271895b130d07663cd81d9144d0a4e5828b0b14660a4a2e6cc1f14961e622dfc4d31ea622222d8c0bb0f2507460e887b2838b01940e245af8746252424e45ad8b6222944d145a783ea16fa070cb0915f2287433d884701c10a961058298853f2c1413d8a87053e0a9400385928b472c3455486ee8b0f1b9c30e458394fa228c469457f85160d322b7cc7d105d11862308afe8ab72c1410683df0279152e4048e868a8b01fc55b451b9a5e160a279caff1566215a240c0030f76158a232c20d11b91186106825a88bb015c1d4403b9aee00ea01fcb0304f60b6401f43a98daa120417e419587520c0200ac015072a0652229cc23057d10e614584f9138910d6372850f05f910c63a4888712321b32214c9770fc9106658685070cde14f21fbc9e7045e0ba21f7cb07123e09045a1893287cf0fbc1f3883e87e30a2c1fb43eb84520a6646780bd053100a6014861e87cb30ec44f42458f7629dc122429980da03d2132cb09103e0a62014c26500510f7e287883685b70fa457140a7960a30ec60a82db014d0f3e5848b0d07122ac42598301094201a41f582c887831eec3a585f70bf2165c27c86a30bae1f4a1bdcb0505161b4a1a5c3710e950d1e50d85f3140d0b2e165858a827b11bc46c86e10b2604f44c043218ece0882179c4330a350b4e0cc82dc859717b4372883c857f35dc6bf857f08f508fe263866883cb2c2c559856f10661da40f0c75d029623620dbc1ef10f1068e439887c81df38dc22e40c998461d0c342403b9846114a019cc2318f9000e31f80330f76017c0018b0d14f6032401d8003161a1eec0f040c996162ebc57f83268077017c0198003161a29ec3dd8b03095a2c2c5d78aff064d00a64d989b50bba223439b4003805213e401982150f76017c3fd83270e962bfc2fc85f70be600ec01987bb00521d2c2fc85f70be6017c1938aff042a1fec27c8bf50e3a16e40a987d30002175c58180ef03ae015c17e81b10526019c1aa80c9000503be09585b90f76))) (q (ReplayFast.packedGroup 6 0x2f940848424865b15c43f841918742064218cc319129a252c3e9432796160e7c3234319960a030c58380b511261cb41478b031436281a068cd1318e603ac3ea80d1193d0c2e44e89988353059c0a281a8860b2be43dc8acd0c1e1d2a14fcac90d95030e0048b050186022214ecd1301d631cc64f87008427131c1098b2c852716241db856284ff2bfc551878884a7017457f820d1616094c12dcaff029213f2129c90315fe2c2c1228149099e11b40b381d30b4d091658588290c8e0bf20fec27b18b9076e57f8d750d7a278a0e8c7bb05aa000c0e841618bee05820e7c287051a10d202ac05500a208540e1405b80b601420e2c46d00ba190c00481c504f62c1c2dc8a8d081e06c41b885f9083e17cc0e7867304420edc52141cf89aa13a43a041c586c21eec13d890b0dd506c63dd874a835f13d4265870683372c2c24082d50b2d0646585846d11fe191c0a4850f0c4206440eb81ae80cb3bd45848f531d123a7c75784d313fe25a477c80650dba256c73e415388aa2c32086ca4b079a2242084c4091311002600484688053002c3e18d5f08810026014800906d62c12004c00913d600a45858aff0012042405a8911021a2c1a084cb050052002448b8b0d09f20022014c02913d60022014c00900520a0c3dd8109160e0d8448586ea82131eec03a815302122c120a9c1531616043457f4029917200a457f8b050f76273c182418995ea231c2c641098f7601741934029961600a40848b09061504260848189160a002436d870483132c0c0848b0b004e054a084c31900122be40848b0703122c1400484f702122c1c57c819b097e0d6c1b183711d6e2c2c014830b1dea16047498e7f1b4238b464583e10efa344c26f879b0f8612440dc886b1a4e2bbc61186b1188e11cc2b887ed149e2c0c7a88f05139e17bc71b80ef1d3a3abc26989ff1e1e200c4e78d27193e2be40b581b91a2639141bd8e4d0416023c2c683b9038906260c48b0483370424583800903362c140048b710856054c415821516162aac4a98109160e2b74435816b00ba09fc1a486d283372c140c4c43d0afe18ec5a883f080532c0c2408b0b02a6012c44d81891612250c53d80290cde15742e1867b14561dcc12285dd0e6a188c4a788670aa900a618c8af91606054c585804b113621ac014882a8313054c585804b0e0a2be40048439160904265818b0b02a603542c3815302122c2a0a9c009161a054c1b8872b1609054e3dd86ea80530854004816b161613e458286f51372119c02e8439039e097c1db885b161200a426d875c82532c8c3cc80c9879a00540fe4009819200245828153161a190c57f81890fb617d42c740c98192054c1498b0c819303245828129001106263678188825324841398371139d032600480c9160a02d45788b0315fe294c14e40c995fe00243dc8b0504a62c1c2dc8129019219ec50e812b112a076a064cda115fe27446938d2f19160de43cd875b188e00241298b0704b638bc73e8b050252344418c8c9f15de03242f780ef138e11cc2b88eb71dea2c2458181531ea63c9c256819a82530c6412d8b0300ae09ec2dc805d14a61ee42d08a430a52192c1b88215025200044aa81d705fa20f4386841f0bda14240d88301066a045437b861a84b7294c14e425395fe002452987b9160a094c581829c84a70bbc3fd41bd86ce13bc1ab4009801224820cdcf0505660dfa004c153161a00242688af9160a273c02e820d0b220dc4196818915b6096c58586d50286097c4158b0911b212c2004caff063200220c6c94b0bad03f6200889e814f2c2c236821f0c49005665a8655196500260538ae51616005458485db1de63c1468989bd193e03ac6d089c70f361d6c62388bb001239fc2b88e93160e16043f681531c8a2c1457f8af903723d4c7938c0f1a4e266461185ef10e621f474e8eaf0d661ff43d28f1f1e1e27fc75b84d2802b054c5868b05014e0024583801515fe2be43dd8c0f05de02f40de81d70335029e0a98b0d0526002458385811d2639fc7168d13137a327c075879b0eb636846238af903722bfc6078d271332308c2f780ef1d3a3abc7228b451606271c45d85710fda1af46ba8eb709a6135c05380fd182a2dcc6af8c1e81fb054c5868f27094a0f02053cb0702a63adc57c81b91a26327c0758999184617bc2c08e7f15fe1af46ba8f531e4e3a4c4be8b731abe307a047cd7515fe305461d80a716d2063427140099a2626f464f80eb1b42271c3cd875b188e22ec7228aff1aea2be40dc8b0502a63d4c7938e93181e349c4cc8c230bde21cc1be8eb700121b04572815117263c14645808f160a054c586800902a2322c5728f051c8a344c4de8c9f01d61e6c3ad8da1188e2be40dc8aff181e349c4cc8c230bde21cc4e388bb0d822e4c0948eb706fa1eec02e8d751ea63c9c74980fd053e0dc43a540fd85661f3474e87f31046134c26b854d00ca172462b8b69196a32cc52583cd0caa0c0419b8eab1d323a1c73e801505de1b940de8018811f2c2477985db011e2da465a8cb3079a193c32a83370ad21fb41598a4f0f9a3a741a1401982ce06c2004ceb715fe0df47228d13137a327c075879b0eb636846238af90372303c6938999184617bc43989c711762c1435e8d7502a63d4c7938e9316060cbc581837d160a006412980091282286c503400982a6) (q (ReplayFast.packedGroup 6 0x2672185cf0b04ef06a413b430995f21f2402841b18fe230ec52787fd1d0e059c0fc835109a606c2182c14d06a10c0e2698b75047b1fc44d78a4f1df220047858f2104790b8e478888e85c3072c518856f12e638dc54c823e852b3a1c11fcb0b1612150c77a8f07052a3a4c35c87f103f208fa074c0e9128e142a14fc29f09bd0b7e79387a085a73c1c5858f1f1e423c5c78c88ef1e1610541a041a39dea068c584423f949e134c77a8b0916163c1c2a1823e856b08542b1423b816a11420e8cf050475068e0d1890d0f42050c0e88350853f22c456541e59dea2c2474c819b09a607945ba8ef9100226bc0a28ea708fe241c0a18af514490a5e0a18350847b051411e4295832e3a64527819b052904be07588b1025d0a563fe84d317f9095e3f688af149e16fa11ec23d08fd06c65ba81b0847f06a45fe423d8f42050a11dc88b0285079677a8b09034624343d0814308fe07461a781c9900206a42a18f04838b3be40d141b19e3e1e840a641a993fe1ffa0d1c9ff1e21066e74f8eb0832f3a743f941919d3a3ac20c0c77d0f8905e63be87c28017002c3e141679ea21e8a0a6cf5116d505167a987a282873d4c5b5413d9296079209dc5971511049629e8b0c820f065c1e3410586162c0205dc0bb1601040e2d68b0681c713d411f40d784762c32069c021061103460ba8178819f095c585408790d62c02042c055087d01ee0b6829480ef068c582405589be1a12002c469000901462478af8800b00141b58b04800b0014586800915fe2ab402a87d70b961dec02881bb12a614540928751053d0146004800515fe01545868aad0b961f5c3bd8051161a037c4cb849f0ea220e2028c009000a2bfc49a8e7f1b42274402a8b0d023203443cd875b188e271c55687d71abe35a42f781e30ae2113c0288b0916162c142a18f070b82293458383651ea23adc77a8e45034623f47438c3b1c9a38dc5b28e2c80ab00240028aff126a2c1c1b28b0d00a22c2405a80770c0a1dbc58281fd10da038c5888b03004e014458487bb00a901de0288b091616150c05a8c9f0012001457f8935160e0d9473f8f511d6e3bd4476878116be3c9c58282971c5a01dc02e80b500a22c2400487b90d0617c412483a3020601ea03bcaf91a2606e46af8aff0d7a35d44bc877d0f8a03ac3cd880d0fc235a40ed84730ae2368403b85ef16e638dc214407b862e030a002c0050f7631ba01ec7bd143e1be2002c005160605445824005800a0dac5824005816a00f40048aff010a021c559860b000a2c1402e807b0f761f2c0e8891f081e066c0828a890ac61d2c386813503de183c06c80d701a632345af818107860a3c495407b819e2c140288b090872002401e80870c062bfc05a83890f76190c0e8840f0b2e158c386821502020174236883f027e051458483e907ce0f7456382c9051e0a6409d8a07093a148c1e7844d068a12ec1f7807a820b00240e88200800b00f4004808715fe294c58280050bf6215410040cf807a00240438aff15f2294c58280050bf621541004087816a01445848b0b010e13bc27a80cf15f22c14236863d0c4a17ac37d82e10ad9033e04383ad042a1ee427a84ef00a22c2405a8b05107a029c386408780a22c240438af904062c2c05a8b0504261aac14380110c7a029c3bb40c3961611b41694087960a1ee405a835301b21c32042c151160901de60f89990c86349a023caff1566053201ec03d16060544582403d80a22c145848b07007a011c57c833f007a1c6457f40478f7201d201ecb05160e014458480b50992017444982b5050a0a6c27a803d07be15142bb8af9072e17ec44c8047161500f60288b09160e2c1405a82b5099212cc1b2803d0bf61eec02acaf9160e0b94386844d019e034c06b8303030208f45ef403d95fe01445848b07160a015405a828509ea0544716829b056a13242598eb716160e24236803d1562190c2f681a9156e02140d882410c1e184421186fd089a17442ea82df0ad9015605a8b070202021c5288077132100f60288b091616150c1c48f071b422bfc35e8c9f12f21df46ba87c509223c9c5838e7f1dea2be468887b9139603ac3868d270f3600f4082810713321d6c24684bd158a0b8c6238f5308e615c40e48c230bde03bc71b88fd1d0e30ec7228e4c80a301445818151160901460048089060a030c028869b00aa2c12061c0c300a2002457f86a3081e04f405a8af1160904f65818a1b1672230c10040c381860a3c4498b068187030c09e805112822c0c50d8a06827b02d45828b0706ca2a1a097c4791885042651d8a0c81771ee403a40b9841a017409e4055841a15144498167028625b42064051801202245858319021202e42978051160a11b402a80bb15e22c0a028c10901722c1402a812f060a2c1400480c3021202e402a83190a5e1a6c1b28050825f2c0c1b4827b06a902e6004808902120c1405c8b0482130c6458583050012030c57f840f160a07145818a1b0d36074426485f3140d014650d8b0b001202241a38a0702da17fc1d183550386144c10a82c100a2058c43040bb90aa2ce42f98673021102e619385991616064421a403d9616011c236803d027e0fea02ac009060a16640448327106a2c2c0a484cf01720dc442e80bb1206075c3548055025e0c040e1821507fd064605a81908213207c50d8a8d1616) (ReplayFast.packedGroup 6 0x2bfc3218afb0e32017402982571602103c58180d50f761f2c48f85b9027e2bf457f80fd0c862bec38c805d00a6095c580840f160603543dd84ef09ea1f2c0d18b09123e16e41c4846d03ca2acc3058c3f0276158c15a82bd146a28e40f783e70a06169425087830eaa1dbc56c8b3e83cb2bec58482b50e1a20f4053413f96162acc3058201187e04ec3508563057a1c342378a35147207bc28185a504fe1e0c1e187550b762b6439c86c710322384469411595fe190c57d846d0e32017458087bb160616e41c982b50e1a045441f813f03c903f657e80fd16021eec3a540fd95fe190c07e426b99160cbc30a8c23196a32cc525864f116d03f612b8aff00a62bf45818b01081e09c457d8b010bea017464f805304ae2bfc2078afd160603543dd8e2d1aea322c1f086bd0302349c14f879b15221f841b887cb1e4e3adc0d18b09123e16e40dc8da1188e11cc1358b0b1566182c29d8c3f0276295c3508a43057a0ad41248a351472344c72281ef107a140c5778b450ef209fc61187870f061d543fc8a0f0bde2bd46af8ad917261e5c71b86c7125a2e0407e84b30652128a138caf9144609c4089426b83462c241c486ec84af095c3218afe84af2bf457d80091601068e57f805315fa2c0c12b8293056e1a6c135857903450ade57e825705262bfc15b8afd00122c0215bcafb15a21d3a0d1cb03103e2a3448f85b91436068c1bc85e110ea19cc27f8b3911a627e42a984e885270dc4395425795fe2bf410342178d461352103cb031602190c0df8afb00ba0b9a0d1cb030ab2081c311405380a62bf40d141d190162c9a0d1c4f916021b6c3dd874a80a7014c5804131856e149a089caf90982288c5144053960e2bf4581829315fa1eec5838b030346085c57d8a95134a0d2c5858335161212cc1c481d105a6238c26784a90ac6021c32c84f509de085436b807d08de212c02983bd04ae15dc04a84270226044409888ce85a7085c57d864315fd0a4e0048afb04562c242598293152a2c2c595864315fd0a4e3dd8b7d16161b641d1895712aa151c26a842115fd08ae0048afb14360b4c1ff86af15fd04c609889ba842f2bf40d18b0301c606fc02e82e683a32c0c57c84c1144608aa071c7bb06962c1c584846900ba0ad433f870d0e96012c14d8b0b08da038c05341a3960e2c0c57e833f160e2c0c57e829316062bf43dd821716120ccc0d181d100ba0d2c2ad86d712ae25543e9429395f206fc2608a2316120d1c3dd834b0c9a01741498248868f2bfc47d8b0b05ca214c3e9433f95f6190c57f8335161223ec58586d90746151a19ac18d14361eec0ed85f905aa21545e1871b075d076e3dd8b270ac6173c2fb894d14ba1c5462041d195fa1eec03a41a386662c1c10b8b09096606e46af8afd0f76322c1f08335193e01741a58249008e02743208d27053e35a473f8e2d19160f841e080b70eb61f840ed84730ae219046938aff15661af46ba87bb1e4e2c0c6d0874b0ac617bc2fc85f71d6e38dc07785971c8a1b5c726846f076e16943c38a4d18763a1c0d18d130a1a1ad20d1cb0707ba3bd41ef86b3161239fc64584d303463be41f8848314960f340cf81a9028a0d445be81d0866b2bf438c8afe86672c1c10b8b0909662df458542d38f7610844ef833e842f2c0c57e805d05cd023e7168d6919162bbc63e8aff0d7a35d460f82171c6e39147268b071cfe0f841e080b70eb61f840ed84730ae203bc1ee8f27160636845b9808f1d0e0f7c26984d70b020b4c407848306662f72173ca1b0f761d2c2b185f90bee0d1c2f98b390dae0cd452e871f076d0a4e5818a230a52214c17287ac82f7190c50d81bf02f60b1c2fb85f3066a175c14942d3935e0a04400814506a2050c3d08f1f05a60b9c77943ff928204221fcc855140d0fc640788aa87c7179c2b386c885272c043e082930a510f7e2c081f887bb16043f843cf91aa18d21e3c3170556082c4f243799606247c4a5894d05fe2ce4352433f831a135210cc28b13d208a20f2c67f03ca0c041e78b030aba21fa0f2cb050cfe15f4180418f9dea065c5278f051d0e07920bfcb0310a614820bdc7c10e9502ce78b8f19082e067c20e811106f101a627c8b031616288c172885310aa0a3c2ae87c1160a017457f8ab3078e1d2c2fb8371121613542b182b50e1a30fc2cb883d06e61a840c781ef08de23643bc85930dc200d410c8069060214242f3817b0846090405940eb81d635a46458d7f16461e7c0bf833e879f0a3c37043c796021f5452143c1816e05e21dcc3a316fe0eb61c483f8806300c4304436b96020dac57c438d8faa290a1c2c46f15822a3a181c38d07090ac62cb86d884af014c018859283cb3a640f281f90605043e08782b1060103f67828ef501fa065c12b8a4f03c90e9e372834c821f043c53f439788360ef21bfc8a3165507967828b0b1d4a0cec35c88cd03c90df63e3872f00a10de60898b16869f349457d8c8b15f2344c577834e86d7089c3e080510b42290c2fc870b18950cce65a8cb31496193c199436780be14421a7cc1f12ce0d0a1a4c5f50fb629bc3bf434589b6134430b430b9dea2c245858f050cbe0c2a0d0c3cd03410d0e6458343183d09de78f82768687232c3a98a650326149a1a0cc1f12ce1d4a169cf1f0bb60b4a19fc5270ea50b9e2a182e6865f0f8446243198f3a)))) (q (q (ReplayFast.packedGroup 6 0x392012cb0315fa2c04014800915f60094018808700a504fe001862115fd014e586800915f62a545858b0500732cac57f4029960a014c0438afd00622c3432c8d7715fe2bf40188025160202245848b03161a014c54a8b0b134a327c0b78ef51d6e14fc7938e2d1916171c36b8a7d14e6391451b8a3f1cfe283c09f816b1a4a0cbc30a831900521e6401c8d7f0fc211cc5a2857103162c3429f86d7147e171c5398a37141e322c64f87991b420f4a0c5ce370b02097426c87af04ad05ae38f8a42827f1b5c51f8a370f762be41be851f0226157444687570735014e58180311602009457e800315f600c4586802516062bf429f8b010f762bfc02e820d02d6188458584811552254c16a81bb0dae04941a58a7311b228d451c8313029608843ab8053027d05be5868b0714fa16e406a8aed1146171c4d183ab1356236c43c400395f62c343dd805d02de2c3457d864d02d62ab43dd85c7056a0d2c12486d7013a11bc41f814b03ce1de4356875500060b54190876282df26ac4b0895f142e0bfc16a80030f6505ae3dd8af90982288c2cd834b09aa05ac42188ad036d05ae57c84c110862ce400182f0804b2c140128c0f004a2c0457e816b02d204e20b5c0311602062c57e8afb05162c24012864d15f2002423382c7164213dc27889f306e217dc20c8b0b070e020c45e416986e22bec0b5864d117a0dea09cc7bb0e95020e585805d107a03d407c821f04ba0c5c38940259602062c57e80311606020c06a802515fe2c343dd8b090126026c59388b901da25741b88617068a290c065821503e626141c081fa825b2c342b580ec804b2c3457d800902d2017445180250859020e0188b0d1602062c57e8aff160e0aec169812d16162c9c2fc85f70a0e22e436d8371161210f43dd8a43147610bc10a808316162c342838aa9046604944728584810718ec069838102aa12fc041816f0dd2052c1898139089618b426d826d0381020e349808305f60bdc464412d85161eec380834b14862c8410a893116120e1c418868b0cb210cc4f7812d0046212c04187be8047008c1cb42d3857600c45868b0115fa0afc5814227961a0b1c11380930ad60b5a15fcaf90f76196452184c114460144113870b17a50aee57f8031161a2c0457e8b03056f2bec02e820d08ce002414587bb056e2be4310816b107e2c2c012814b12a605cc3ac8469069602e215bc5a104e21b6c1798b0a847301ec11c418b96020adc0c587d51485062e580818b15f6002457e40399aee35fc01c86b7057d0ade5828aff03162c0457e800915f600c45868a7b160624c458589430cce036c593820f032b286c33e418b8062022457e40eb960a344c57c8aef0926349452583cd08ce01742ba820d032901866bb8c8b1a26137c6b48d7f15fe2be459183d301d6124c0c580608193322c26f8d691afe00e423d80c90ea50a4e5868a7b0b8e25ac593427f85161c7c233871702e61d62138c0270db61682132c25d07b5068664f84dd0341098e3aa8c8c8253322c094856e80ab01546bf42579616150c783846f12c6391451882439c9a06c64b981b084572c245f386731341064e0be8193170505fe5818af90aba1eec48f80d50b5205fa04bc4cd012e21da112cb730d6e0f520bbc0d5081e090a018c031160904ee3dd85f905aa000c3bf40fd960e13fc1868a1917010216335820080a717d4322403195fa2c0c029891f16021eec06a817716022bf4042805301fa2c0c112813b15a61eec3018b0b099e08ac4d280870dd6290c1a5821500fa00c427c828b10b100c648f808d134a02ac3dd834b0cb2180c5858389099e238c3e58a7d0b720cd436b846f0d1e0b742c1873d006209042598427079508ae30186211615089657e80531606247c042808d0b722c245338b010f7608945818b09103e247c2dc852d054e13fa112cafd16062c2458087bb045613e436d86ea82ef2be42ae85a902fd04ee3dd8b2b0da22c2a042cb0300a62bf458080d50f76247c12b8b0315fa03f4580805301aa04ec0bb87bb010a182c03a8b7909f207940ba87d2810b2bf458180530f9603f458080d5027605dc3dd891f0b722c2c2678389094212ec259847709f208947938da11c5a322c1f08d5f078212445818afd0d3639f405b813b16160e2407e84cf11c6014c58080d50f7616e44528bbb09d23adc5c085630f1e0d2c490875f045e145c10a876d1a26327c58785270a6601f46bb84df00aa124c0758753010a1b5c4068e3708f611bc4bb847304a239145c982e0844b178c4d188130ebe145c5d382bb0ab2135430d82250ca2188434786d684af2be42ae85a902ff2c0c57c855d0982288c0bf82fe83cb0d2c0d14177801213444c78afb16562c2c158817502ee1f4a09dc1e516162c0c0298b0915fa2c0406a87bb01fa04ec1d2822a83cb2c0c57e80fd16022c2412b84cf00a6207c06a87bb123e16e415381e509f20cd43104257845613e428241e596121eec2dc85af04c6279c17441a3856230fc57d83b10ab504fe0e780b882772c0c584881f151a247c2dc8a1b0c160a9c4a086ff04ca229447b40fd9606014c57e80fd1602035457f813b081e090a09dcaff0012021c57d40fd83462c2457f805301fa0e3c27c828b16021c4457d87d5142a1caa07ecafd16021eec3a5805304ae2bfc580840f15fa2c0c1b8827115fa) (q (ReplayFast.packedGroup 6 0x75c000868b046e0bfc585835904b2255c350866b156600a43bc878713b100665818025160e008c5808afd15f600240098aff0732000c00c802b005e3c140dc8e7f19160f84693829f0f3605e47168da109222a4462384730ae2017427784f509323adc35e8d751e4e00c45818b0100462bf457d80090026009457f839900ba3c1464583e11a4e0a7c0018499193e3adc0bd8d131abe023a018cb091dea00c4689811715de38dc07783dd149e012c5808afd0f760dc4375404b907a03e405987fd02de3c7c5ba84d307be3a1c28e8b731abe307a01acaf9098206fc51187d316121fec38682b510a620f417280a680632bf457f8399001201a2017cafb00ba29241f4829915c500ae00c8afb002600945808b0300462bf40048aff0732017400184ef09ea122c24a8b07161611b43328a4905322bec02e8b0b0b16184c236865b01d2097443b82d10122047c01a401995fa2c043dd82b480272c0457e87bb004a006400981d503a62abc1b8874a8027004c57f864280332c04011801315fa1eec7938e7f1c5a2c0c64583e1161a14fc4d28a95193e2c2c7838019126202241a58b091dea3adc1a6832b0a8636843218a430cb202ac6af8d770fba0e0c2e38ae7080a02dc1e08e451a26018433a8a73092238dc40687f91c9a03243f38b450ae206c200cc013181e2bfa009c02300262c0c57e8b0115f2130400c83710bee274c26a812704d2044a00cc01315f21682009c0a116022bf43dd8025002607540e988cf170e1d2a009cb031602008c57e8afb0012017464583e11a4e0a7c3cd81791c5a368424881b9160e028475b8f271cfe009457f8d7515221af41cc8a27193e11cc2b8801316163c140158b091dea12cc00c8371170e274c02583530b560a6c023828d050e0d6c01780491abe38dc0778c1f07ba2dcc527892d1d0e0f7c2698b75100205bc78f8417078e1c1c253858d015a0a9200cc0a1160e00ac58484b31602008c57e8afb002639fc64583e11a4e0a7c3cd81791c5a368424880251522289c239857115fe0e64004805d1d6e1eec793840b042a00c4029828d050e0a6402480ad014a02a400c8e3701de129c41f81ad08e20ae40da8e451cb2393461d818f06521c8403c80f680a72c040508afd005600c43dd8025081608545848b0706ae0d341b1806f017e29542e284b314aa129c2318afb00ba08a40eb80a5107e06b422d81b3055500c657e8afb01c500ae58080131616008c581802515fa2bec00480a115fe037c7828399193e06e475b8c8b07c2349c14f80311a26357c0474013802600940508b0716022bf457f839900561eec295402b96121a2c57d805d042a020c05483ea80272bec2368afd00462bfc1cc8b031602002402e8b070142009450d80df0026085441585f70bf22e1c2f985b300560dc410b89d3051e103427988151326039437f82c907da0872015cafb19160f84693829f004a02843cd8a91144e38b473f8b031602008c57e8b0715fe0e64009821510562e1c143828d009203bc71b85b31abe037c0bc8da1092211cc2b886bd1aea06e475b87bb1e4e246c4e985ab01d6307c5b9892d1d0e014c015866d0f0a1c2419286070b2903ae57e8399193e322c0828799005e344c65a86010d75004e57d846d00ba20fc052829900260e9a06fc9d517190286580802315fa2c0c58680a116062bf40118b0115f600240018aff027e2c340048b0b0902181416a8537164211a418981ce81432be426087051446166c26a408395f6017410a868d15620b2a017cc8b15de1e640988d12805738b452682ae804f344c64f8c8b1a4a0d3c0d08bfa8047008c27c86db15fa2c043dd86ea80472c3473f8b0715fa38b45818c8b07c2062c5848ef51d6e05f45808da10f76020c09c84f709e21bac45c83710bee17e464f802701062bf4580817d03162c241c68aff0046089c57c402796163c1455482330a0e049406f85c70e6615ac27d896514ee29cc57f8d77148602ac72280eb15f20a743aa87dd04fe09ac505898d1b1a1fe46bf8c470fce2c8c2c0809b168a15c471b81890485008e583818b16120e1c21e8b01010604e40128a43042a2c341c68aff15fa1a2c45c87bb0dd617e41b884f109ee05f45818659086627bc01780270cf2008c27d8965005500be584809315fd00ae2ea8135118e1d82011c02f004600ac050818682732bf436d8b268107020c5808b0d15fa0adc581408395f6119c57e8b0102fa062c5848aff0c9a06dc27b84f101062c0457e8aff02d204e2041caf913e60b1c1b885f708322c2c1c38083117906de5808afd0f761b6c3a541898b1a231c10480b301f505f60c58b09036e024c58380d31b4238b464583e115fa2c04004832f0f3605e42488d2515f616047498eb71dea2c3473f8b03164e0afc1388087134a290c1b886db097e344c6bb80391416327c10a8d5f070213dc278835b15de3c146238061068609342398e3701de2dcc2b8892d07ba22bc54f8a4f09a63be4140890d1e160c2c13b817d031106de57e8b0100122bec0438afe83172c3457e8b0303162bec58087bb0dd617dc2fc88210e4606dc1498931010e2bfa0dbcb0b0cce083c0ca418b95fa2c04044800882df05143d0829681cb0f8c58140318d0e00c2014c0291615014e1ef84d31e0e203c1f882810b02256c779823c80630634294402983c2) (ReplayFast.packedGroup 6 0x8a025cb070b720f5c39885008093136445a403980c21b7c09440359aee2bfc12683010b9a2dca018caf90f921542016caff161a269404d87bb09b22c9c5218371042a0e0407d80f100e20c042de8984805722a461c4027825e0cba012c25d107500665828b0b12622bfc60780188047000c609837105dd00665808afb00122bf2001c003160900562ae8a23020d004e27c83348023327c1a78d251a262be46458027002a0892001c01100062bf40bf8b008023006401280111b4238b464583e10056357c1e0849103a607542458485092a12640098b0300062bf458080d50f7616e448f802309ea13bc27c88cf16123c9c0168c0f142622e43fd85631aee17dc75b821503462c2c471890b006a233c1938031048900d6692832f0632311c23980351612233c5418ab106b60be43df830106b211141df8111138500d673e8571005e14d41188241021e0a9c1c98027022e38dc077892d052900b60018b010026009400c802b00462c240ea81d31606004427c8afd01aa1eec57d820d005a182c03a81e502ea1f4a017cb0b03a6075441a87bf00b203e407a812303be0fec44281110bd500b657d8b0b00b60912015c02515fa2bfc38c8b01181e2bec02e801300062c0c06a87bb005600b41008313056a0a62016ce2d003200940088b0115fa2bfc6078afb19160f84693829f160600ac1468287009238dc35e81d912ee368414780030f761c6427c820716121d2c48f80eb1aea06e46af8c1f16e617a449680f308e6276c75b83711e4e327c2458485092a12645858199047e04547438e891a2639f40868c5e80572c0c0018b0115fa1eec06a80130032004457f8c0f081e1c6427c874b06e22bec02e890b005630fc124846f062a2b1a015cb01004a000c57e87bb0032004457f8c0f0e3213e41038b090e963adc1b88f2709de13d40798e2d19160f8457d8d27053e076423981b9193e35d46d08485092a126458581151a26045c71b897713b600ac584835b05f20d6422283bf0df6082c41e402b9cfa03bc11f8e870a3a2da46598a4b014d004600c8025002207540e988cf00560dc41a6402b803200ac5808013002200940e981d5119e000c57e802d1616180c01a802f045100d60a98395074d00be57e85b91606247c3dd8bcf072a2864117819301f900b600c802500220754581801303a6233c015800315fa0e24016802f189100c6106883d03ae0134061402f8a6a28641f7401195fe190c5818b0100262bf457f8399000603543dd802515f601740188035160200bc75b8003002600640128b0300620a1c14680231dea1ae464583e115fa2bfc35e8afb1a4e0a7c0ec80491c5a38dc4bb8da11aea0604248847313b60a3c48f80eb0372357c60f8b730bd21fc4527892d06e200ac21c8f270732017464f840f02ee035403280110c1602141008a5706261a84689829918be085406381650af500d6585820106260a6415a401184260a1c1da8011119e1ddc04b8081014d00c60178371069900be57e8aff07322bec02e80131602000c2078b0301aa1eec012840b042a00bc14c8313015214ec3468b0a805f2c0c0128afd00062c0406a8013003200ac57f87bb08162bec10a85b9123e2f3c0bb803115f60174236883f014a00bc1f48ae280632c2c3058085156608041898c4904aa0e5439f82f5158e090423783c511ca28ba017c389099a312412580d6805b2a0c1d3402396062bf406a87bb0b72247c40f82a7004500ae58180031612207c57e8a8d00262c0406a87bb0b72247c153822f029e0ba2011ca8d07ed00660018013161a228c57e8b010f762f544d586ea80272bf4580800915f61eec01280130ff6303c2b189d715fe0164262401395fa2c040048afb0e022c0c00180d50f7616e4586808714862c9c32c8a7d15fe00e410a83710bee11f43c883450356026c58582b116c208ac189869f15b627f407d89e901e228ec30c843d0432097c04084f1085e15241238bf3172d000e57e8b030046000c5808b27148617dc0158b0300462bf400980251602000c19a8b09160e2c9c2fc85f705622c2c34588b9148608546078aff0f761fec00c8495090a122c27a81d503a620d447188cf0f7e0164448835501f203d408881df13160fea00ccb0115fa000c45c8023181e2bfc5818b270bf217dc1588b0b12620cd458485431e0e290c3ee8eb71dea327c0558da11e4e39fc7168c8b07c22c3429f86590b8e1b5c7228a73146e05ac38587f9080a283c692832f1a761e6418c898d0076311c00c402b95f213041848a2316721c2c50440198fce38dc5a285710485000e009802315fa00945818afb16021eec001820d005a009457d8b0115fa004c0018b0300462c1c02e86211616006424a802b005e00c401a8b08805b2be426081bf144602ec2d084d516121fec2fb88530b3620f402e811305ca2824586824901f20e8c237848b03be00b406140358b8a1182018cafb16022c0c57e802300ba0b9a017cafb1602009457e800300ba00ac3dd81dd0ff500ae57e87bb00e900663dd820d001204ec586867912a60c4c3fd84690dae0a6405c400395f6004c5808b0300462bf400487bb15fe0e6400184f509de00d45818b0100462bf457d80090026009457f839900ba000c2428495160e04ec3dd80190152158c3fd874b056a092417381ef107a17dc14c806d1612))) (q (q (ReplayFast.packedGroup 6 0xcb4527809715f2344c00e88f5182e07e42698069135e203c62b8d5f0021029602e800304f62bfc36780ff08c21b94324841f0dc5025e58087dd002a042458385b9005a0f445108845086101c626a8b2680632c1c479879480332c0400a8a3b0f7600c419e81f70032155c3ee859f0212194c447406f9abe0f0201dcb01160e2c244f38b01160e2c24582800304f63adc01684e900b600ec5848afb160e2a340018b0504f616e4000881714ea1b3c21b403b89aa0bfc0168b090d3638bc6d08c8b07c2349c037898d1416311c2398afb160e2a3400a89410bb63bcc00186c115fe2c0430186b91cfa1eec188827301c2344c31081b915de3c1401d80ef065a293c3fe806306a2050c0328b7509a607e460b8e4511e9016e58080151282000c4fd8b2706e2107c05340558d4600e417f40538d46098417f403180460cf4392402d99160f845808009065e1e6c0bc8afb002a28ec74987bb00063adc0168b0100122bec00a8a3b0f7600c44fd8a4712aa13543a5402d961a26944a98a95134e019c64f89fb1c5e069c6d08087164e290c2488aff141617e41b88215188e31741c080fb11ba11cc5838e7d00be16e4016834501da04b45888f0500e2034430c869f15f2344c1b98e45026e2c24393801d004621cc47a8077033e0cdc02988af00a900c658087bb00060a3c01887fb18b900c65808b05014a327c001828f037a1b046d08eb700122bec645832f1a4a3a4c3dd801507c22c1c73e85b9015213d4368803115fe282c4c68b2b104a27b404d8c471e0a093c05685f90bee0dc448582b1083e0d747178473014e2c2477a8189016209bc1338e450e922d14487891512e61cec56a805b0f32293c01d87fd11ea018c60b809706a102c62cb825f00122bec3688a3b05fe158c34f85850fba153c176855f0e52198455d40ad8f761d2a054c00312f62c9a053cb070b72005433384d5041e00e2052c00915f61eec36140a18082158202aca4f09a6018200ecd2519162bbc1978afb0076232c6928c8b15de0cbc57d8d7707a600ec00e8054805700ac586409f94da152a02cc39504f1014602888c100b101865ba81a900c10276583850109fe2b8200cc557067a07dc00c4069838a0724031806906a101860308065060901a60a1806500d2150c78288de812f050c74c806503222802047c58100a102166af880c810723d41a88c17028607e450080648027004c580407994760e14585406f87c20a7c197406d916625e428d40699e420b7a032cf1f05bd018e793814480c33c9c0b3405b9726065a02cc7e9032d014e3f487ec80a31fa43f8401180222bea025c941032900d615e8b00802b00540018b0506c209ec4858a12805f2be4583812b128a00d42ab88a1005d00e65838a8d0e810056585800315ca2bec00a8642806b2c1c2dc87c1151a19ec3b2812b143a103c5668551127617cc17f888309fe162440e86350ece183441540318012190c57d402f960e13fc54687030bca16da00ec01d018d008e0f58204802b005458040198ca2167a00acaff002a2c2c5958b04802b2c14001827b002a2bf4593837106990056583801515f2008c57f8b0b08da00640d78327041a096c3e084ef15fa00d458385b9003213bc57c8aff064e2c2c23687c10a7200c424a81d30d021fec04f87bf005e2c22018c01916162bfc0a4800304f6133c0f681f5013a058401c8af9143a00c42a085f30e1e1d1201ccb0911c6110a01ac03516120e2404f803903a626c43fd87bf005d00e6585801908da2bfc1c4809f08060524267845911c6083402e81a5035e000c13d81f103ea104406e84e500c6071c4938051109900d62dc8af90f821a02017c21f0e19008e0118afd000609ec0e8402399160f8400a8d1109be1e6c4ce817915f22bec36f8d2515de114c24d8d77184635fc001827b00322c2c57f84cf1cfa13d427c84ef1b4214e441781e30ae23adc017801909f22bec00a8af90f822c1c50e86770bbe13fc57e85b90062076c4508022805f2c2457e8389045a00d401c85f906e2242c20f804b005e313a025cb0715fa16e457c87c10f1e13a45838afd1e4e2be43e08e7d0006012c5118e2f01de38dc11f89251d0d00e66af8f271b42016457d4035960e16e457c87c10006228c609865914fa29c41b8890b01562a9c54e841f15720b8c0254023902e1d1a00ac01515fa000c13d81d0802b0064001801500ae094a00acaff1616188469280191b42008c1a48c9f00a62bf45848d5f19160cbc6b480390f76238c1c484f907c2263418c8c471e4e13bc001827b09ea35dc73e8b071c8a146445d857100ee016c4858eb706ba08fc74382b3182a004436f8015006a031c12887990682115c0ff405b95fe2c2c3108d25003236840118349193e014c57e8d5f19160cbc6b4803909f23c9c75b8058805f2c2c1c484cf055200ba01ccd771afe00e457f40599cfa322c1978d250632311c1f0898d117615c47228afd1aee2bfc5838077047e3a1c1598c1510be0042029cb0715fa000c57f8b0b151a16e43dd827b013623ac3a585f912162ae40a784e8809b1f443db877e804700645838003090e228c24b8023160e29e4451800304f62bf42dc8b27121629d405888170fa5008e5848afd15a611243dd8a7d07960d2c499827b083d006657e801900462c3458388a30cb22f52011cb051602) (ReplayFast.packedGroup 6 0x18e5ba87fd00c6019404b83508017357c57e80051a4a002a04fcd5f15fa00146928440813b00dc0014097829a00440a1403b802200ea031c01100c5025654a8b0c811b0dac586408386fe2c32040c81b161901f64208b0c80e3004447d406f89f62c32036c011072101a64328b0c80cf31445864061971a2c3202ec9a11619016e3488b0c80b32a6c586405792be2c3202acaa51619014e4538b0c809f2524586404194f62c3201ec961161900e658688a901b5004657e8053000a004401c8b01000201541b28b0714fa2bec35489ad160a02ac5818375007a015c04689e10022014c5818b01135a1b5c51b8b07011a2a54585862b0c722cac34785310aca1ce44318871140d00e6008805316062c040028afb152a2c2c02b84cf000201541ba8365160e00f453e808d06be0db402780ab160a08ec59586590dae11bc347836f0aca2c241208041147a094401684ed00720734463857715f208441df8047088a1c4c160899a80af001457d808715fd015602a8aff000a021c57d405580222c040028afb00a62c0c582804f00ae0d540c18b0900820a341438055152a2c2c000823b106a01643dd8b0080b3158c10a87d500fa00b42f58c85113202544674057800a2bec3804055891a0d4a029c01100020da40278b0504f60d52027c011016a0002008c01109f2245c582404d82e2013a025c15f02ba12d2023c9010bd500160028002802b0054585825d1222117c1ce83f28023000c57e4005800a2c02004cafd00072c140088003008e00540048b0d0c05011e58382ef16021eec1a5404187460eb201cc4c3023200e201dc32d03f2293c26987fd16ea018c032814306a100e610a81cc806f2c14581827b16ed00d604f8be3182d00ce57d8a3b061e0d9c49c40318d8a1892017ca4f09a62c2c783854300c100b651e82dc804f047c2ce40239616117c353401983f22a5c0cd40098012008c57e400980322c040048afc80332c1c013801917220052013c02715f900a659c804a804f000c5828b0115fe026c000802d08762bec583827d00322c3400a85b90f76009c45c8029164e158c0e8895d01a20dc425f82150f4e0d140d580fb01960c740408301018203340008003086610bc15189c8805b2bec5848b0700322bf40134029961a29f400a80db114e173a013c0150cce08e2011c00100062c043dd86eb05060dc462e400b8882002a00ec06d0f39006657e80118006000427c897b164d001e019882e80032bf45808001161a005401680030c062c1c1b087bb0696019c1aa40018002000c00383710e5a2c12003cb010f761d2a000cb010002058c0b687d280032c04016801100320e64583840f0b721eec00a80030b2e00bc1b8800115f2294c52b84e9160a09ec02e841f0ac600d412483d10fb20c544088a0d140a2884133819c80032c040178371160e000c582827b00220e6420f802d0032017402b801d1612112420780150b2e2acc2dc87bb0002294c56f81350ac6190c15a81ef0cfe0b6c0138bbb004632343c387550c6a09042708007183605cc0144027802a017416d867f026a2c1c001841f1612009c11a89330752098a013cb090892138401b8593107e03142724001960200bc1b88b0700062c1413d80110732107c016801900ba1b040dc8057003a3bd45848c9f081e1af400a86030d7216e473e8da11d6e1eec64583e1040213a417f8e2f000200c41d48d75008e06042938491004e1e6c3ad8c4708e639145a28973065a293c01c84f509de190c15a870d1a4e0b6c33f80b30f323c143fe8c0300c62c8c0414039805e25ec001402f96021eec3a5401d960e103c2dc801500061a8c029802f09d20bfc147805500022c1448c892300ba107c1b880bd0dca20ac0eb82150faa1f3c3ec8a410279006657d87d50f76158a008cb010f7600442fc874a8023000c582827b15fe2c043dd803b002227042fa8371003a13d42778563121608541ae801900ba1192011c50f00ba2c1c001827b083e2c0400a895702ea16e401687bb0892015c05c845d03462954506822d046208d4020830102662d2431a8975172e145c5f982230d3100665808b070006107c00a866b12ae05d457f802d0c0616e43dd8afb1476199c34f80d115020ac44f88019026a2be427f8039009a09042708041004609d41628698809b18d425d88e511ce23a40aa858507120164183811a80732c1c27f8135013a0f241c48489092a090434c807d0141008e2f588850216270a00ec00312f6270200cc33d00461c9a008cb0515fe2c0400885f506e2006402e8464803300b458384e90b722c04582803b00e2000c13d801106e2107c01c8ef50062242c00a860b12aa368475b8afb147627ec1338a750e9216d45428a8b11e223e40268afb0e7600545808109147617d464f8b070b72007468986f107a200641ec830c803b39f40168b070d72000c3608c8b07c201bc71784911c8a1f9c1978a0b188e2d144b9832d149e34946bb8aff002a180c00e88f5182e07e42698069135e203c62b809b09a20c8c1ea824f15a9013657c83d112260f6400c84fe80232c1c5808b0500e200040528c8b07c201bc6d0802d160e00545808aff160a00ec038860b1c5e12444aa84e9000609ec3608d770c061ae473e8eb70f762bec197805b13f621240268a0b0efe3bd41338c9f1c8a311c3f38b4512e6)) (q (ReplayFast.packedGroup 6 0x14402c8afc800f2c0457e8003000a2bec0318007160e01443ed891106e2070a003c05500ca2be40038003005e013c00d8051000a2bec3ed806305161aa451d8027014601d450a87ab0072004c355801f0a2210cc21583130076017c319862900661d3414486bf01320bf2003c00300a2001457d87db08ea006c031806515f210f401b828b004228ec0138075142a02ac3d580390032007400986ab003e14445788b61008a001c02d4045886610ac01d805f0ae61fbc0228593061a0a8440c842280cb2bf4028800515f61f6c2614005800a2bf2028c051042a290a028c02f000602d457e806700a201f404d80fb01b22d82028c02f161601440324067800602d45838911001901960138007014901860178b0b09b2097420340098012000a017c061005e2bea030c08715fd000e0018afc80bb027457e4059800e022202bc00700e100e60038038807b001c01e4055800e296a029c00700ad00ae003802a80a3001c041404f800e168a025c0070101012600388be808f001c3c84043800e01ea020c0070b8d00ee003806e806b001c0344031800e019a013c00717a9008600381ba803f001c02e401d800e016200dc0071841006600380548027001c0294011800e013a007c00714d1002e00380408013113402182ac800f2c14004815115fa001c57f8005181e2bea003c00f160201dc585801316120e2458280010012133c4718afd000e17ac16e830107f611bc22b846b02960044005800515f62c043ed86a90c6e174a005c09b0092012c616400795fa0024582823b000e02ec68940079c8a38b46d0800f160201dc58580131612027c57e80051a4a137457d801d159602146238b4500122c14471800b0922000451887e71abe3bd47838eb7001a006c00388f500a20f94527801f09a6006460b806d1cf9006e00d89990d52327a00ec9bd12f2008468940178e260fcc01382ce80272c0c57e801315fa001457d8aff0c85004e580800f001a2a3403b8b0b099a2c1440f8a1b000200240c6801700260e8c1c483a1073e019422384eb07f221d403f837712fe1e341b980a9079e2caa009c00515f62c2c12e846f07fa2a3c1f9814b002625bc4304017801e00345468a1b00ee2c2c58280090dae28244a68b391656026c26488eb014d004e11d81210091003e27c8009122e2c12000c013002e003c57c801d00022bfc0e6821509862bf2007c01315f2003c57e401d816a000200bc01315f226c2009cafd006a004c77a8b0906760c6c0008005160a0ecc57d8d2500ee368475b8b0b1e0e025c039854314be005c0028afb0e01005e64f8017011a02bc4bc88b3003a35d434b89c71c5a39f40428a4d188e11cc722803b1646357c44040179616005c04881010096267c05a808f04220cc419c8047006100d603e8b0b006a136457f8afd000a021c57d4035960a00d457e80a4806b01f4585800d15fa30842e386f28027004c04e8afc802701dc585800d0026013c5348b15160a09742e38b1a802700d44a68013129626a40308afa806b286c1fc801300ee2c2c0308afb031a0b345828a5f15fa003401a83bb0712139c4b7407380e6022c047c4cd04ba0c8a009c013000202d4048810114a22bec321401380ee2c2c0068aff011e000457f807716162bf4582801301422caa047c04f14d211f40418b04811b0544582401f96123bd400f4013816a001457d8b05050a01b40098b0881130034530800517aa14bc57d87ab12e101fe584818512dd00d6002803515f501f60318afb000a2bf203bc06315f6001457e407194d200e2028c3e500a100ee47a8c1700ee00ea036c54503a601c2031c001160a054458186d912ae25542e78afc80c3001457e403596021aa42ff85fd013a0034584818d151a17cc1758860805f001457e40218a72327a00fc54300c5006e0f48998801b0034582400f800a272c57d400d80362c240078af9160e2bf4002809d15f6023404e8a230002007c0028afb13962bfc3458071001a20d200fcb0b09920b9200dc01b1602003c5838afd15f2287400085410f72158c38584c91411006e57d800515f9003e0078afb000a2bf2007c001016a003c583800106ca0d4a007cafd0036004c57e800515f6003c3218afe801f006c5838b09011e007c57e800515f60ee458284b3000201fc55b831303a601b458586d912aa173a006c00f001a000455b8b04803f2c1c0008365016a0d4a00dcafd000a2bec3218aff15fa00bc00f8021003602b4583800106ca023c0028afb012a2c2c58280d301122c241a98035074600f402b8251109621840ab8457096e12e44ca82c316bd00d60178b0715fa034c0448b090042006c000836513de2542017c02f15fa22e2017cafd015a001457d8b01005e1eec2b182150faa0e0457f402f805e2bf4002864315f500be57f8d7715fa093401a8da1013e357c0028c9f1166203462387b1011e2c0457d8001160e132403080ad012a349473f88811646078c52185f90bee3adc10a807d160a39140e68d1303fa01dc43981cb133238b460f88f516e63bd45848e7f005e2c1a01acafd164d00be01a802e815b02d4000408f813a2bf2017c08f07be00ba025c15b02b2012a054c09d0436000a009c01301390136148804c802300441da40a782060272052c659161900d601a8b0481431a6c04e409784060022032c85d0011) (ReplayFast.packedGroup 4 0x2c1457e802f0006001c58480110012000411d800515f61aa408c837115f22444026800f160d00260028afb00c62c2c0038b0900220004275800900620992004c003000a2bec0038b09002213ac0318b0b00022c0c1b482d900122bac5c44001800e2c24008800100162bf2000c02f0032000400a8007161200440028afb1616004c50d8aeb09b20974275834d0de610bc00b4001805e001c5848011000a2bec58080191616004c50d8aeb09d60974167800d00961364000841307ea0504516893e8027027457e400d80322c2c12e8b070026003200cc00300a2001457d806300322c1c48883710d51006602e80071612015c0028afb0052199c57e400f805e001c584800f00a2001457d8041009200ac3d5804309b600d4023814b0626199c067802516150056001802f16160e7412e84d900d63004011400b80160102009c02f1616039c26c8014800f2c0401780070126001457d8051003a004c23786d7007a014c4304013805e001c58584d904ba024c00080190bd6006c0098061005a0c041c58025051a0b3c08e831e803b027457e401b805e0c0c5854019800600bc01f8013000e024c0028afb1616097426c8019000a2bec028803d00a6218200cc6d708de01e41ed814718c1004e01780070126))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080004004000000404002000000000000000488400000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080004004000000404002000000000000000488400000410000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080004004000000404002000000000000000488400000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 82, 87, 91, 94, 157, 170, 178, 206, 218, 235, 250] 0x400080004004000000404002000000000000000488400000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 47 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 46) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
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
    exact (j5.mp hpred)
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
    exact (j13.mp hpred)
