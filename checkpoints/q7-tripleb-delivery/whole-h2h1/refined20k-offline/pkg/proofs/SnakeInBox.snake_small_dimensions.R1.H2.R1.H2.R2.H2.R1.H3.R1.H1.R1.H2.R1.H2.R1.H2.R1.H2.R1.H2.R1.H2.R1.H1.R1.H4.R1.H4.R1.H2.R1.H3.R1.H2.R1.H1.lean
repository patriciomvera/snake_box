import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1101e9)) (.fork (leaf 0x390360680ca18822024) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x123896)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x7a0d416825)) (.fork (leaf 0xf21d42a835) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x106605262)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f23dc798d7)) (.fork (leaf 0xe21b43284d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x12a8a4)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xb4561234)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11e635270)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1121ef)) (.fork (leaf 0xe21a433829) (leaf 0x145683504))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xe0dba24c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023fc4087f)) (.fork (leaf 0x10817b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11161b434)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2102202402803004)) (.fork (leaf 0xf61dc39863) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xfb5ef3dc)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc4d82302)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12de54278)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 1 2 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 5 7 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 35 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xee19c23827) (leaf 0x1428d4))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdbdb024a)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xf61cc1d833)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x10ce12266)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0xfe1bc3384f) (leaf 0x149862))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf3de0258)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbd5732e4)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x125e44274)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d61b435863) (leaf 0x14585a))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xe65c5250)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3ac668cb)) (.fork (leaf 0x13224444809) (leaf 0x2b9))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x116e2626c)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0xda1341680d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xca15426845) (leaf 0x130830)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x121812)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x134e6227c)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 19 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 3 6 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(inc h 15 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ce1a433847) (leaf 0x1418d2))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x124898)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x7a0ec1682b)) (.fork (leaf 0xf21dc39837) (leaf 0x150870))) (.fork (.fork (leaf 0xd613425843) (leaf 0x109e0c416)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ee39c6b877)) (.fork (leaf 0x10716d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12b8a6)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xb8569236)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12263d272)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xe21a432829) (leaf 0x148689288))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xe35bf37c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2022043c861) (leaf 0x15787e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11462126a)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x14620c11803)) (.fork (leaf 0x1e61ec39833) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xfe5f525e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc8589310)) (leaf 0x17a2844e89b)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13e8cc)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 2 3 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 6 7 (by decide))⟩,(up h 78 [77, 80, 94] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3945686d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x12681c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1a233c2884f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1538f6))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x134838)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x5702e)) (.fork (leaf 0x1021c437851) (leaf 0x14a864))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf7de825a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0xc157b2f4)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x129e4c276)) (leaf 0x1e63ac718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d61ec35863) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x129822)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3ac738e3)) (leaf 0x15626c45883)) (.fork (.fork (leaf 0xe214426811) (leaf 0x11a62d26e)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x7e0dc0f817)) (.fork (leaf 0xfa1d439835) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1035ff3fc)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x122894)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x137e6827e)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 69 [65, 77, 85] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de3ac658ab)) (.fork (leaf 0xee1bc34867) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd5da4246)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x7e0dc17827)) (.fork (leaf 0xea1942a835) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x108e0a264)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1da1b43284d) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xee5d5254)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0xb6565234)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x139842)) (leaf 0x1be36c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d21e434867) (leaf 0x146685508))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe25bd24e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x15687c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1358ba)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e61dc39853) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xfcdf225c)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc6d8623e)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12fe5827a)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(inc h 1 6 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 6 4 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xdcdb224a)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xda19426845)) (.fork (leaf 0x1021e43b869) (leaf 0x1528f4))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x10de14266)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x159eac556))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf5de4258)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xbf57723a)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x13b8c6)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ea3cc72875)) (.fork (leaf 0xde1ac3182b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xe75c7250)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x19226444809) (leaf 0x63e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11862926c)) (leaf 0x1ba36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x7a0d40e815)) (.fork (leaf 0xf21d439855) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1025fd3f8)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xce595242)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x136e6627e)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 4 3 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 23 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 8 5 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xce18c23827) (leaf 0x13e675282))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd95ab248)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x720dc1a833)) (.fork (leaf 0xee1cc33837) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x10ae0e41a)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023e47b8e9)) (.fork (leaf 0xde1ac3384f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf1ddc256)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xba56d236)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13a8c4)) (leaf 0x1e63ac728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d21e434865) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe45c1380)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x18622c41803) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11562326a)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x15222414809)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xca15422843) (leaf 0xff5f73ec)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xca58d240)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xe619431823) (leaf 0x133e6027c)) (leaf 0x1d239c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 11 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 2 7 (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 22 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 7 4 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de3ac738cf)) (.fork (leaf 0xd219c32849) (leaf 0x144681286))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xdfdb824c)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xee1cc33863)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x110619430)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x6b056)) (.fork (leaf 0x1e61ec3a873) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x12e82c)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xc357f23c)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12be50278)) (leaf 0x1d239462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xe21b43584d) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xea5cd252)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xb255d2b8)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xe615429813) (leaf 0x11c63126e)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x7e0ec0f81b)) (.fork (leaf 0xea1cc2a835) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1318b2)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd1d9c336)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x140850)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 21 0 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 5 4 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 0 5 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 9 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd4da2246)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x15a29416825)) (.fork (leaf 0xfa1d432835) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x107607262)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xfa1b43284d) (leaf 0x14785e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xed5d3254)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xb5563234)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11f637270)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023c4778e9)) (.fork (leaf 0xf21a433849) (leaf 0x145e84506))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x12781e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3544e895)) (.fork (leaf 0x1021f43685d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x111e1c436)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x2402803004003004)) (.fork (leaf 0x1e61ec3b873) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xfbdf03de)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11f88e)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13d8ca)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 10 4 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ce19c23827) (leaf 0x14167b284))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xdc5b124a)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x20230440841)) (.fork (leaf 0x108177) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x10d613266)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xf4de2258)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x11d80a)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x126e46274)) (leaf 0x1d639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d61b43582b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xe6dc6250)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x19224444809) (leaf 0x2bd))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11762744c)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x101dfc260)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xcd593242)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13f8ce)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 19 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xee19c31847) (leaf 0x13de74282))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xd85a9248)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xf61ac1d82b)) (.fork (leaf 0xfe1dc39867) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10a60d418)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ee35c5b877)) (.fork (leaf 0xe21bc3382f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xf0dda256)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xb956b236)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12363f272)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21a432849) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xe3dc037e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x12622c41803) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x114e2226a)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x12222408809)) (.fork (leaf 0x1e61cc31833) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xfedf63ea)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x120890)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13365f27c)) (leaf 0x1de3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 11 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 2 5 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e23bc758cf)) (.fork (leaf 0xe21a433865) (leaf 0x143856))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdf5b724c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xd219c32863)) (.fork (leaf 0xfa1ec3583b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x5d03a)) (.fork (leaf 0x1021c434831) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf8dea25a)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x11e88c)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13c848)) (leaf 0x1da3a472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d61ec3582b) (leaf 0x14685c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe95cb252)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xb155b2b4)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11b62f26e)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x7a0ec0e81b)) (.fork (leaf 0xea1cc32835) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x103e003fe)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xd159b244)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x13866927e)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 0 3 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d638c6586b)) (.fork (leaf 0xee1a433827) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xd65a5348)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xee19c1b827)) (.fork (leaf 0x1ea1d432835) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10960b414)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da1b42682d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xeedd63aa)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x11b806)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12163b272)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1d21a433829) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe2dbe37a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da394568a5)) (.fork (leaf 0x2022043f879) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x113e2026a)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x11620c05803)) (.fork (leaf 0x1e61ec39863) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12f82e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xc758730c)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xce19431843) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 6 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0x14267d284))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdd5b324a)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xde19c27847)) (.fork (leaf 0x1021e434839) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x10e615266)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x4f01e)) (.fork (leaf 0x108a0f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12d8aa)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xc05792f0)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x10c159) (leaf 0x128e4a276)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d61ec3786b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xe7dc8250)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3ac728e3)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0xc214426811) (leaf 0x13783e)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x13a2540e815)) (.fork (leaf 0xfa1d439865) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x102dfe3fa)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xcf597242)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x13766727e)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 12 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 14 (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(prev h 4 5 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(bitC h 43 0 5 (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ce19c31827) (leaf 0x13f677282))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12581a)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x7e0ec1b833)) (.fork (leaf 0xfe1dc33837) (leaf 0x1518f2))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1338b6)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x110a1f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12c828)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xbc5712e0)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x125643274)) (leaf 0x1d6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1d21a432829) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1288a0)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de39c678c7)) (.fork (leaf 0x18624c41803) (leaf 0x2b5))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13683c)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xba1340e80d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14c868))) (.fork (.fork (leaf 0xca13424845) (leaf 0xffdf83ee)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xcb58f240)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13466127c)) (leaf 0x1de39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(prev h 3 4 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 22 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1d21a433865) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe05b924c)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x2023e440879)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x110e1a432)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x73066)) (.fork (leaf 0x1e61d439863) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xfadee25c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xc3d802fe)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12ce52278)) (leaf 0x1da394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0xda1ac3284d) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xeb5cf252)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xb355f2bc)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0xb215429815) (leaf 0x1388c0)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1422741081d)) (.fork (leaf 0xf21d432855) (leaf 0x14e86c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x105e04262)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xd2d9e33a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x139e6c280)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 5 5 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 0 7 (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1111e9)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xd45a1246)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xda19416825)) (.fork (leaf 0xfa1d432855) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x106e06262)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xe21b42682d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xecdd2254)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb4d62234)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11ee36270)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x114a27)) (.fork (leaf 0x1d21c434867) (leaf 0x145e84286))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe0dba372)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1021f43d86d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x111e1c268)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x610a212422843084)) (.fork (leaf 0xf61dc39853) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xa611421803) (leaf 0xfbdf025c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11f80e)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x13d84a)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ce1dc33847) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xdbdb035e)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1722dc1c837)) (.fork (leaf 0x104177) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10ce12422)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023e460881)) (.fork (leaf 0xde19c2782f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf45e1258)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xbdd742e6)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x126645274)) (leaf 0x1e63ac738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d61ec3686b) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x104139) (leaf 0xe65c5388)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3ac678cb)) (.fork (leaf 0x15224444809) (leaf 0x2bb))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11762726c)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1308b0)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x121892)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 19 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 3 7 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(prev h 15 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ce1a433827) (leaf 0x13d673282))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xd7da8248)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x7e0ec1782b)) (.fork (leaf 0xf21dc33837) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x10a60d264)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ee39c5b877)) (.fork (leaf 0xe21bc3584f) (leaf 0x148860))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf05d9256)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xb8d6a236)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x122e3e272)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1d21c434865) (leaf 0x148689510))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xe3dc024e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x20220430841) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x114621440)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x18620c21803)) (.fork (leaf 0x1e61cc31853) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xca12422843) (leaf 0xfedf625e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x120810)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xd619431843) (leaf 0x132e5e27c)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 2 4 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xdedb624c)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x20238440861)) (.fork (leaf 0xfa1ec3983b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1348b8)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x5b036)) (.fork (leaf 0x1021c434851) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf85e925a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x11e80c)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12a64d276)) (leaf 0x1e63ac71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1298a2)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xb0d5a2b2)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11ae2e26e)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x13e25c0f817)) (.fork (leaf 0xea1cc32855) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x107147) (leaf 0x103e00260)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd0d9a244)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x137e684ce)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 0 2 (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 9 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de3ac6586b)) (.fork (leaf 0xee1a433847) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd5da4346)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xde19c17827)) (.fork (leaf 0x1ea1d432855) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x10960b264)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xfa1b42682d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xee5d53a8)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0xb6d66234)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1398c2)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1d21a433849) (leaf 0x144858))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xe2dbe24e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1568fc))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11361f26a)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xf61cc31853) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xfcdf23e2)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc758723e)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13065927a)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 10 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(inc h 1 7 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 28 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 6 5 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdcdb2362)) (leaf 0x1622b4558a5))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xea1942a845)) (.fork (leaf 0x1021e43b839) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x10de14426)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x87)) (.fork (leaf 0x1de1bc2782f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12d82a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xbfd782ee)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x128649276)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d61bc35863) (leaf 0x14c691520))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xe75c738c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3cc6b8d3)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x118e2a26c)) (leaf 0x1be36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xba1540e815)) (.fork (leaf 0xf21d439835) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x102dfe260)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xced96242)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xda19431825) (leaf 0x136e664ca)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 12 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 4 4 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 8 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ce19c31847) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd9dac248)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ee1dc39837) (leaf 0x151872))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x133836)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023e47a8d9)) (.fork (leaf 0xde1ac3382f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf25dd256)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xbbd702de)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x124e42274)) (leaf 0x1d6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1d21a432849) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x128820)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c678c7)) (.fork (leaf 0x14624c41803) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x115623444)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19222424809)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xffdf825e)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xcad8e240)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x133e604be)) (leaf 0x1ee3bc73867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(prev h 3 3 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 7 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de3ac7386f)) (.fork (leaf 0xd219c32829) (leaf 0x144e82286))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdfdb836e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x2023c440871)) (.fork (leaf 0xf61cc3583b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x72064)) (.fork (leaf 0xea1cc31853) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x12e8ac)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0xc357f2fc)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12c651278)) (leaf 0x1ea3b472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfa1b435865) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xeadce252)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xb2d5e2ba)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x138840)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea1d439835) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd212423809) (leaf 0x105603262)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xd259d338)) (leaf 0x15a29451825)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1408d0)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(prev h 5 4 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 0 6 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd55a3246)) (leaf 0x10f1a5))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xea1941a825)) (.fork (leaf 0xfa1d42a835) (leaf 0x14f86e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1328b4)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xda1942682d) (leaf 0x1478de))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xeddd4254)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xb5d64234)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11fe38270)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023c4778b1)) (.fork (leaf 0xf21a433829) (leaf 0x146685286))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12789e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x185703604))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x13583a)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x640a813024043084)) (.fork (leaf 0x1e61dc39863) (leaf 0x14b866))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xfc5f13e0)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xc658523e)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x10218428821) (leaf 0x12f65727a)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 6 3 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xdc5b1360)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xba15426845)) (.fork (leaf 0x10a177) (leaf 0x152874))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x10d613424)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x85)) (.fork (leaf 0x1de1bc3382f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xf55e3258)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x11d88a)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13b846)) (leaf 0x1d639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf61bc35863) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xe6dc638a)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x15226444809) (leaf 0x2bf))) (.fork (.fork (leaf 0xc214426849) (leaf 0x117e2826c)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0xde13c1780f)) (.fork (leaf 0xf21d439865) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1025fd260)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xcdd94242)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13666527e)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(prev h 15 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 8 4 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ce1dc33863) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd8daa248)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1622b41882d)) (.fork (leaf 0xfe1dc39837) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10ae0e264)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x112a23)) (.fork (leaf 0xe21bc2782f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xf15db256)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xb9d6c236)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a844)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21a432829) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xe45c124e)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x14622c41803) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x114e22442)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1322240c809)) (.fork (leaf 0x1e61cc29833) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xca13422843) (leaf 0xff5f725e)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xc9d8c240)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13365f4bc)) (leaf 0x1ee3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 11 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 2 6 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 7 3 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xf21a433865) (leaf 0x1438d6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdf5b736c)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xea1cc32863)) (.fork (leaf 0xfe1ec3983b) (leaf 0x154878))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x110619268)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x6a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xf95eb25a)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xc2d7e23c)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13c8c8)) (leaf 0x1ea3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1468dc))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe9dcc252)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xb1d5c2b6)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xe615429843) (leaf 0x11be3026e)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ea1d439865) (leaf 0x168eca592))) (.fork (.fork (leaf 0xa212423809) (leaf 0x131832)) (leaf 0x1de37c678c7))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xd1d9c244)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1386694d0)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 20 7 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(inc h 5 3 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 0 4 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ce1dc34867) (leaf 0x141852))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x124818)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x620bc1682b)) (.fork (leaf 0xf21dc39867) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x109e0c264)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12b826)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xb7d68236)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x121e3c272)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xe21a432849) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xe35bf24e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x2022043e879) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x113e2043e)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x12620c09803)) (.fork (leaf 0x1e61ec39853) (leaf 0x160eba572))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x12f8ae)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc7d8830e)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13165b27a)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 2 2 (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 32 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 6 6 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da394668ad)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xdd5b3364)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xa213c2684b)) (.fork (leaf 0x1021e42c839) (leaf 0x153876))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x10e615428)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x5602c)) (.fork (leaf 0x1021c43786d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf75e725a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xc0d7a2f2)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12964b276)) (leaf 0x1e63ac718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d61bc3582b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe7dc838e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3cc728e3)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1378be)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xea1541a815)) (.fork (leaf 0xfa1d439855) (leaf 0x14d86a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1035ff260)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x122814)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1376674cc)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 12 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ce1bc33847) (leaf 0x142854))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xdb5af24a)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee1dc33837) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x10c611266)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xde1ac2782f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12c8a8)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xbcd722e2)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x125643484)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1d61bc3686b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xe5dc4250)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x18628c41803) (leaf 0x2b7))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1368bc)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x13a2340e80d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1005f93f0)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xcbd9031e)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1346614c0)) (leaf 0x1ce31c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 3 5 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0xe21a433849) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe05b9370)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x2023f44087d)) (.fork (leaf 0x104a07) (leaf 0x15587a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11161b268)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x79072)) (.fork (leaf 0x1e61d439853) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xfb5ef25c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xc4581300)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12d653278)) (leaf 0x1ea39452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1141f5)) (.fork (leaf 0xda1ac2682d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12a824)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11a804)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x11de34270)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x14227c1081f)) (.fork (leaf 0xf21d432835) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb212422809) (leaf 0x105e04406)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x123816)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13a66d280)) (leaf 0x3d03e0780e91cc32054068))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 5 6 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 39 4 (by decide))⟩,(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x3dc456418d91721e1c12b40f1915a23c4078408f811e063445642d3983a30c20b1cc9302c63252165cd3305950b4645682a101e10b3e24f835082cf059c69e42cb82ce34ea164c78d11710b1e3f388bc84e722d4139891b04dd0b1624f8352858722c424f82548583337421e8cde857b349c2858d2882cf34dc0b38d388577094c42742b78e320ada15cc65b0cb2050215bc7170281071e0e388b0834f069c45e42b5880224ac20142b391721d3c4b58748827704ec0ab42b1916a187c34542ad84e622d2137c26f11690aae38887830ed90a9638e8140811f023c459859b117109e645a82a104f10a8e13c88b4836b06d445f4297861e0c2c09f428787fa101404a8439029d09b645881510936068a098c74702621d32135c151084d098e45f864f04c321ac428425f9166051411e425b83d209e212bc74f12be1d3212ac1c11161094e3d587ad0281094644188be849f1e043c288ca849b1d5c3ad815684970234119423f81f603f40a74231910622e2117c8b3047a243411c422d811a22cc44388b884570d641af814e844f35646b441a5834a2e52112c1a51725088e0d28b90842b06945c74213834a2e320b6c16d155108460b68aa6841f05b4552420d82da2a8a105c16d154105560aa8a9a8413055454c420782aa2a5a101c155152907f60aa8a928313062453e41fb831229ea0fbc18914f107be0c48a7683d7062453a41e7801629b20f2c1971431075e0cb8a1683ab065c50a41d1832e284a0e6c10d13ed06460c889e6837706444f24193832627620cdc19313ad061e4e4819b030e26ea0dcc19b136d06de45386b6836b22f444186c70fc106ce07888ac83532e9c5d481a78d9222e20d2cb8900022e2a0d1c1bd1161066602688b0832b1ebc3d88140807f0cdc01f833e831f22bc31a89430c65020e4f789f10b1a020c45b418d8b3222e20c4ca7102ba29ca0aaca8f1522054e458815302aa22cc30788bc830b29fc4828a8082f72aac5568175830222c20b6ca9d02c22a7a060c5bb018222d2075ca5d14b623f451840e3948a038c523400b8016295c5228a470222002c0c5819714ae03ac5048a191452002c0cb810d14ae03ac52c8a3d147e28c45128a170346281a088c8fb143903ae5238a4513fe23cc500400b834a03ac0cb8a1b031628340ca89fd032227b4088817502f606140c4816d0016359c6b2897c8017002c4c5416d82da26620c4c18d134506160c489b082f706144e0417582ea2742088c18f13bd03ae0cb818b021a06440c98a2d145e287450c8a09141627fc50089f913ce2764075818702f626e44dd89b5135204444d340eb9392270c4e280eb033106960cb818b021a29045218a31033a28a450c8a0b034727dc4f788ed13e1067651888f71439066e0cd89a502b2269a0cdc17b135106662ed88ac832f283c0af8a10831704340ca89fa821b065c0cc818b030e05ec4e589cd138a26e44dd89b5135204344d341998326276a0cbc19113d106560ca8193031e27720cac19113d5064e4e9800313a906464f0815b13c5063e0ba818b139d05d60c28175137d06160c48185135d06260c68189134106360c6818f1aca358c4bd418f801626220c6c16d132d062e0ba8187137905d60c28175135906160c48185133d06260c4818b1ac635844bc418b8016261a0c4c16d1329061e0ba817b135505d60c28175133906160c281871ac2357c4bb4187801626120c2c16d132505ee0ba899b02f606146ae8d5b12e50616005898082f705b44c7417582ea05ec6af8d5d12e905ee005898282eb26440b6c8a91319002e452897e801300244a0800a82d3002449f800a82cf002449e800a82cb002449d800a82c70024499800a800f0024492800a800b001446d800682c3001446c800682bf001446b80068007001446a800680030004469800282bb0004468800282b70004467800282b30004466800282af22ac45388c6829f22a445288c48283229c45588c2827f229445488c0827b226c005413b8daa001a09bc6d1000d04c63668006825f184c003412b8c22001a094c5ef0005048e2f68002824317a4001411f8b4a001a08ec59f000d046e2bf8002822f15f400141158af6001a089c571000504462b78002821b15b4001410b8006157c00041078006157400041058006156c00041038006156400040f98006155c00040e78006155400040e58a92002206cc52f0011035e294800881ab12cc00440d3878e0022067c3070009032e182800481930c0c00240bb85fe0012055c2fd000902a617d8004814f0be400240a585ee0012051c2f5000902861658000813f0b24000409d858e000204dc169000902660b38004812f0594002409582c60012049c161000902460af800481130574002408782b60012042c159000901de0ab800480e3048c000406f81560012035c0a9000901a6053800480cf0294002406581460012031c0a10009018604f800480bf0274002405d8136001202dc09900090166035800080af019c000405580c60012029c0610009014602f8004807f0174002403d80b60012017c0590009009602b800480470154002402180a6001200fc051000900760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x89e11383b503ca35321dac0091aa90bce1798d0f076a3412179c2f31a3108961128d0d076a340a112c2f31a2d088e1118d0b076a3402111c2f31a29085610a8319192108560b18c9e841f083c18c8c8e841f058c64e420d841a0c64645420d82c63262103c207041a06a45d9420d878e2f02103c3c5179d080e101820703522ec2103c3c7177d080e1e28bcc83df07bc10181a9175d080e1e38bbc83df0f145e541d183a207bc0d48bac83df0f1c5dd41d1878a2f220d2c1a503a2075c5bc41d187962e1a0e0c2250382075c5bb41c187962e120ddc2230376075c5ba41bb87962e0a0dcc2150372075c5b941b987962e020cdc19b041e02d45438206833705ec55940838106083410181ef1509020e0bd8ab0809f07440e080830376066c0dc804e878731dc63a83c318ea0ee463b43c38eee22da164c2c9078622b2198c597115a023c2c98330847308e4459439982b602bc046806c8703056c1c0436f873222fa0aec8b3028a0dba092c15d02f20534092426b910622f4443888904d622ca21bc8b50502096a07bc8ad00a2008c07b427592961db207ac8b504e2244c13a40f181e203d2098c131117102b60af80ac884f109c45e44338cda22ca218c66f116510be33588b2871f0e3c45b400180021a92216c7e3117910ae3f588bc88531f9445e44218fc222f220fc7e9117905a60b4854688271d3c45c440f8e9222e2206c75111710b3600082cc88170574092438d871a22da1c8c391116d0e4e1c988b68813056401341c3838622c2184c0050611101e21488bc87fb10c445e43f3885e22f21f6c42d117905ae0b0816a82cb059425b41bf837e22c20cfc19f115d0afe0ae85f2846f08dc4594235846a22ca003c007057d08ee11d88b287cf18b445743e58c6a22ba1f1c62f115d0f863a688b887bf1d1c45c43dd90aa22fa1ebc84f117d0c5e42b88be84ef214c45f425790a222fa077c0ef115903b607688ac83ef09d445a41d584ee22d20c9c257117102d60fb80b514ca03ac52d8a5d14ce17744568a47149628d40c980c1143904462e38a1c816b0f5c0ea8a47148a04440ea8a4507ae02d40c98a37143e07440e080830376066c02781b91366237c4da4111946228d40888192816b02d450e430598960c1462641a1834222ba18ac315062e04fa1edc8b1028a072c0e343d587aa04fa079c0f31159013e02789c683ab075452742bd857a34b21ecc2bd1a550f5e0ea8a508107020c4f941c18382280a065c2450486053c16e80cb067d0d966838d0906ca129445e43d185de128c1bc4221843a241c11043659a0e20ec684436197f20d845fd42af966219e459942a798961d74626429f811a22e43c388ac83cf00140a741d796de05b45b641cd967e2d045988b33164a248c58e41c5867e237419d419d916608ec119842f00be0dfa0cbc1c51161062e170850907f9062616e84390801061630e8623028105b60b68185055e22c20c2c69b115905b645a829f054e22cc34e88ac82ab0e8c3ae88b6821b10ac45e40e38e121c140a040dd97f20d945fd400b830a0f440b6815503222a340c481d7039a002c086818b032e29b452d8a6f143a067406e8a5d0b9a27c206ec9f71416038c50e8a5d14b627fc50080dd0bb222b2071ca19140e285c5158a3d01c6294a0e6c1cd144a079c0758a3883af079c07581d7147a29540058a6e87a305ec55b418595962b241e88ab9030a2aea1e8c1911512082410881fb82f62ad20c8c1fb07a2075452a819103ae28fa1e8ca6b03aa293c5228a4714d2297447f8a5a83ab064451d8a39033a064e0c38a208323061c0e68a26830f07541e883d70322064c027818687af020c4fa43d183822812027c8b1138a013c4e143cb96f6001c5be43c7976a00145db43c597861bbc5e24319990e0c6464243b599fa122467f42bd857a22fa0f2cd4902d2352a004cd510012354a0ebc1cd145607940e0818b141107360eb83b5010607321dac1c1140d05ee555817b116a18a455641a997522e9c0d482ef117908ce11988b287630f2414343af917e0ae4152884e838327fc0478a00837b296c52e85e10bbe055a042c8b1037a02140e043ad917e219c3258854875720a440a43a79036258c40a437599ba114c66f436b86ea0dac0a7439f916605241b74397917e213c4b38854847b08f44594387917e220c3d1884e82eb05d431088b4819709041218247029e0d9c1c388c8807f0cfc01f840507fa032c1cb439990ca1e4c42b4397812a053a1cac6c70ea10e2e11f814f0062036a1c4c501048e08721c3c47906d20cfa1c0c1ed00d90dfe21c843b029d0df605b80b9027d0de61a9835711ca0b24456437784560ce21b9c737116d04ee45c875102761d1a1b7c243047508e61198239010e0d26122814e868733743f98cde8437086c474821e866303dc0ab8005047d0cbe2f185e511950c9e31f864311950c8e45882cf093e0b0c1a681bd014a02140a742a58e3e0a9218ec883110e22f413688b286371b6c0a042bd9a4e34a415e886d116d0c663c488b8860f1c4445c43058eca1d840ab43038e9622e2180c7a70f4a050217fcae715f90bf65988249166503d607a88ac84e309c445a42fb88b2232217cc8b1038e242c12a42f78fca25743f442f5915a0a8407b42f39a22059468942f1923a09c209dc11d02750bb615480f685c7) (ReplayFast.packedGroup 6 0x86205dc0bb0192071201fc2e1007d153e3628000846f22cc11d88f1046d153602688ac8a9722c40e188e3032d15260268322878700c41db83c2872b1e0c1ca45478552068a02ec1b300ba03b228bc8bf0a7622e43888276896b22141eb43c385c211f419b40938432024c10e410185b60cfa07fc0ff0202232215dc8bf110a0aea0c8c1e5159e22c44578abb09d2064456b8aea86cb0f0c25a420d8a2e0f0c106422386ca088a0b1c3c302c5115e0f2845684270f9410941ef87ca07ba101c3e5040512461f28490833707940cd454583ca0642013c04f03ca009a05ac1e5016906e602783e503ca06e461d41a9809e07941f281a882b30794027815883a3013c1f281e503a1082e02781e5041505ee02781e502f62d32024c1e5009e01220f5c1e5009e07aa041c1e5009e020a23fc00b08fd110e0f283e5009e110a228c36508a10af61b282bc88ab0d9422a422586ca089218cc365063112e628b84b8896f145c25b420f8786083a10ac3c318e608522a1c5171955150628b8cac8a7f22d414d843688cb119424488168a7b05e40be813e8a77134c45c4537917a054411d453385fa2cfa0cfc8af006a0a340cf453180561302297cb3104ba2cca158c655056114b61af8031067914ae45b807f0a120e32294c8bf0caa221c1eb45279172221c2c9830281eb22d414080f48a4b29742ee8a5a83ab22d40bf829903a9148e45a829b016607da05bc04f03ca2b3c05b45218f320c5a28dc35b06ba23221b9c22b05d20d5a040c07f01020dca26fc50909bd0816325864d1166081428ac2990545144657084e90c7e22ba23cc16708a60b2c28a43d1905613321bcc37907a2069a005c1e508f2146c56685190a22002a28dc19b001514662748ab88a2f32842618ca283cb29fc09c8a80809f145c027857903c9145e45781e50072013a28acd47001114460c880b48a1f126423b450b82fe060440a45078b7e17040a04501917e221c13b44fb901e0f5a27cc8b502fe0a8413944f79162012c45884a302a205f40d142cd85d60b3227ac2a111590d8e1b1814e80db023403644f39172221c2cb83de89e3339c67482c1198e334226fc07f09bd07866688ce2830f2b840f08ae281d72b3c0fe4083830e03ac04144ef980613b65ec8bec89d72b8431d8ae289d32b840e98ae2821b22f4086892d07e5139e65d8cd089cb19fc0ab44e38d7e055a270cb07161d137e09a821889bb2cc433f8b3289b720ac40a44d983fe080409f44d783e607d409f44d5984230a2269c8830a3e22f208ec40d023a0f7a268c4d11159077e0ef816489a30a8407644cf988631621f2cb9705ca2e6208ac3e3022a0f92266c1851029132e0aa814e89932c3c59244c785ae04fa17bc2f7117913161e783cd027d130e3d988be89830ce4494833c88c3142c13b444f8fde1fc40ab43d58a16095a1e9c3d307a9068609a848705c2062c49a83fa833f22bc2438135033e243c0d041cb8396073c0a7444d80fe0e3a225c2e1090e0cda1c0c07307011126015818308110ee63bb83b9116d111e65b8ccc841b329c63d820c888b3144632444383723102220cc25188110fe6128c3a887b2ffc60a41a983522fa21e2cbd517d1084e10983c487972cdc5a643c796162c821dacb0b164d02de05b8afc804f009c56c42f3957e2b62105c02715a507f655f8ad283af07442278c5283a306e42268c3c837306e42258c26837306e42248c16837306e41e58c00837306a41e38bea835306a40dc81d103ae2e7a0d4c1a917ad06e60fe81b9088e2d920fec17b088a2d3a0bdc15908862ce20acc15908822c8a0acc159087e2c320acc0b7087a2bfa05bc04904162ba2024c02703fa2b52013c1eb02f62b02007c00f001a05640248297004d01b60ad80b700ea0804036422790861ae20c3c18708c1020e0c38a4b01060ed453141eb830e07ac1138a4c857b0bcc15e445585e61152228c45108a912fe66c8cec897b336c67544bb99b233aa25cccaf198912de6578cc2896b31c410a44b3988e317a258cc4918b912be6238c5c895b307461944a797ea302a252cbf71815126e5fb8c0c8923081c5f041a596b20692247cb5b034912365978b4289172cb45a14483965e2d1223fcb05162d002e0058af488f3002c5794461949607aa0c3c461030e288a230ca1f146d00266a08008842334fc00442099a8235120fdcd3f1a8902d605a8adc833702d456d400b816a002c56f419183362b0a05ac46103f6084410480b503222a2a230c19b158d115e0cd8ac48013350c00441679a6a059a15ecd250579115669182bc87b334841ec44539a3e0f62179ccfb05e5114667c82f2844b33dc112431999ea0892111ccf1044508566418214841f3204107416398fe058c18c8c8c82c7058c64d444f98721136611844b982611265fe83cb97ce0f1e0d48bd2840f2e9410342039746080a0f7cba103dd0f165ce81d08353075c1e283c7173606a45d543c7878e2ee21e2c3c5178d06965b581a483832da40e041bb96ce06ea109cb630371075e223821307962d840eb8b7087970f2c5bf44479696111659a8443963e1106584843f95f610f6572820b95a207f60bd8abc83d72984041417b876a05ec10581fd1506297c0f5417b82f62aba1daca49044f287c519404f936a013a0f2c9b3009d0026113800903ca353a004c0091aad))) (q (q (ReplayFast.packedGroup 6 0x2fb2277cc0308f318ac6144453987e0c9a0ddcb51037510f645f87a3110a15041cb4261917e176c13043e585ee18aa189c45b08ba053a023c04701620c4a007c02b001d06a60d4836108790d0e1e2843c858f022c0a7418f83d21484459412b917a22bc3f885ff058e04ac0c742f797ca2f441b084ee8527089423c425d8a760c5a106cb3104ba2cca0b5c60b05ed05260af8156807705240b54029805200ea0f2c2931191075e52d856d005e053a0b1c8bd198e33441a1412988a60b2a088c6130a6604440b1404f8c2604442998129041a0f9402781e503ae319205bc533022202da21ec613087912b630984ac85a7184c16940278222009a0dcc613022214cc09481b88353044429981a882b30444299815883a3184c299811102520742105c111041505ee088853302f5012608880488107044404142ff8a660bfa23fc53308fd002e299800b160a2c62221c6130a660444094844282cf18540b342cb8c2a0b2a315c613183118a62998b028c4f14cc58044098c26306a01dc03b0811102e016800e81df022c07741438286102a23cc61508aa11e2312c2fd1635188624483348c3704b42f642f9904e206a064c8250f322052010c02100a20be2035c06b00a6032230cc4870669185e09a85ec8ad315a45f246159172185445e8d2f112234c230acd2f0a3e34c2309cc0f0ace30420e6cb2b0399097612e8259029d05ce0b988b08a672bdc0f88af883f322cc58e8b290a6507c60fc88b50cae07c44594401880a241c200461186920882307c55719a9183637286e9028115e61e5821286ef053c0188376807315e401c88ae8c130b8419f46078e0222e2207c29911690c0e45c830312d2103a000c1410712000211ec349047907ae0f58111943a044406088ac8c0b1dc407182748b8f150c5f8441f8dba1b8c0a0433b826a171a0f5c1eb0106149452342c7858e257c20f402f805e014c19d418985ba062448384048c07053c16f828686d72fe41b58bfa8c0306ec59d8b5084b722d413f825a8bfb17f41eb41638252058c0f283e5009e075c63541bb825206ea109c1290425070609481c0891f04a424741a5825206920d4c129035117f64a983168bf70edc45b45f787a611f423b45d78b66175a130c8bf0e0e0982268c8ad009a13422fac8bf0be71c441eb45f1826610ec20145ef854e30da270cb3f039a0abc27045ed8a1208622f5c707116d0d8e570864115c50d0e6718ce5068632cc22340dd97f22fec06e83628bd300140ab45b1917209342d885930325179e121821e8ae3022c2b842c584560b122f2c247048223222f1c08b01e508de4598243029208da2efc35711ca0d4a2edc64f0ca205022ecc4a3009a0d322ebc5b7032915661de8558857f183415f45d38956117c40d45d1917e16d41eb45cd91620a640bf826c8b5f22fc3cc85ae82532d7c1478b5c816b02d45678ad68237046c09481408b8f01fc14682191232085a19bc47d05ae0cda2e2c14f069201f4056c06300ce016c05645bd903a254440942f1804201440df42ad916a0bc4156443182da0a642184065843e019404b822a8b7706640d145b58e3622e22d8c8b9049a055c35f840c8b5f1c1c26645418dd61bb415c44cd90ca12e2246c8270999120e246848316622ccc5948b1d12462c6a28ac6ed102912e645f825712ae0c5a25bc8b502fe1452092c12d024906760ce88bc86cb0d9425c4215842a12e20f7c215096d06ee0dd81ee8337066c57740b5816a2bc225cc5410971169e2a08cc0840f058c6288c6a8407080c1f2820717c516961018bde8a87080c5ee416382c6150a107cc6f041d12ae25588b08b4703042d788ac8a3f22e444a851f116514de06085c711590a3e1478699115d0c8e06085c51159015602a83228a4322fc0fc84b4889b22dc284844c89a7221c459888309a614da158c2b11169112629088be86270c4c22445a18a1a21f20dbc2e5036d14462888ae285e7115c179459f8dda1bac0a0459d91060c5a2b1c8ad0542158a2cdc485090223222ccc88704ed165643288be8b1f31b4107458d8a3e0c5a131c8bf0f62098a2c5c04b0811162645f86ed0b0f06541eb4585917e1c0443585838c9614022c0c7a3117d0876140821c8aff02f405f813e8afb0d9425b457b869208da2b9c343117915be2b788b9054e22da079c8ad01e62394171405b80b6017c10e432798aa0b462a18c6902c5078e570832715c5042657081e315c501be08485dd115901a6456804d05a1019e033806f0439018e0318069043915c600d801311660a6c11c456f98960ea4626456d94ba296c0848525115915ae373855c8ad32fe44988bfa888b111410645678e2a22e218dc6e1063515961a18cd1196632ea2b1c04d01dd1556458817f0aa9158645e843b02920432064c0c9029d019610c8065043d157e5928b3a8557252415541ab839e06aa2aec9490ed9156e0ca86eb00010d26121834887131c3c3898140859b0b5418582cc839b2d040e68b1b16490dd60f4838886df220c1b742fb817e1022177ccdd19be0dd417d41a785de069a19cc33b124e0ce21bbc47d06ed032e23e80ca8ab30ecc46445578a8232fa2aac49f03450e4e49383928aa7172c2e481408a93023c1ef42c39162152402ac8b1008a127c1a880550585010e02180f08197130401880ca86ef0c341bb4551825a) (ReplayFast.packedGroup 6 0x6ae23e849f08ed026645b84fd074a0e32044c0990112065a019c0330355067645f87a30b39050e45981510339049e09381428be705fc2dc88b48a2b1b7c06440b181620a5219ec2db06790fce45f83f311720e4c2f9449980360074186822b05d212642ef40b9998e1094664402b82a2101a008c0b9005600420cbc8b1032e239c0e3440f8c3e1a72180c40f030a0c04376869c881f1e94375881c86030614180881a829313ac0a4818685131c7438f82a5030a1452130c6eb0dda098206ac1750c3e22c420782a281a703540694169851205a235ac7990d690c16182800309950e261c481b88d6b219c11d46a1832a22fa037ca5d00de296a0aac2df02aa0e321b9c373029d134e45c84d307bd08d611a82328cd307c41eb464d910616744a983d68b4322d414084d7054512b60f882810bb90b4616884ad18ad089e0f8864d09bd06de0db85a1044e21fa2eec5370d0e0a8a291c8b50a46245429f43ad917e1e641d6451f855201340e444df851a137a26ec5f112521a4a1eec4ab093216f21c9c51f117a224445c42bf85fa1374459419b83362b8405a854515762ae448b8ae280df1774037401180220e4a136c0f9057d041e083866884af09b445841b98f2a06e2111c8390d41058e1118162847722fc1ee896b04ad07b60f6823a891f1c7424744cb8996312a2cec59d117d1ace00b8013030d1ac600e8019030d062e09a84870315083e1078c5518ae1abe1538c21087d1a9e35388b68d331a6445f46ad82c20c12355c4ab103508c6118840c8527338c68d829287fb22f41fe890d07d9132e626856f0995113645b82e108991aa6033838a8d4f0b541c742d985b20ffa352c5ab1169008e45e810d125a008c1bf466f8f4619ba011c1970046068a34ec69d102d1a7e48781be8b33128c026869f0bb108f611e88b28a5322fc388859912de14a234ac13f0a7a012c0e4460988fa182226dc61f09b519be41c86e70b790c1e16483070ab9153e45e84a3098a19ba0dcc6ab0a9d028e05183590389013e0dc8445009e15261538c20872b22f434a814e85c71524171436998ae0b421b3c39511710916121824506ce0da41b8814e8d4708dc31ec14f04560ba42ef4163998e32f4668816319d218f2350c4ab03320d3434fc92f069d1a764b888148b1704fc14b83938a7a162a1c8c8b707260e42336c45711622b3c56b866c89c32c3c0fc8b2b09c10be60ba82f88077053c1a4803a835f2b840c381af00b91a6e413881483b3023c1f040ed915a0234076416791721e1c0b3418795c22b8c458818703b112d645f865509691a6632a83d68d2f22fc38883868beb22fc44185f481eb07c407a4523916a0a040f485228d2b0dfc17483fc8d2704cc21d83fe8d231994056466f917a09141a4837f05d219ba347c13307f61a3604c808903910afe12982be8d170d44052834c8d13134c45c4685917e095c18b81f109a51a0611682328cff1c94159467b85d609aa33cc2d3095d19de6638423199119d61ae81c482af13ac1b181568ce70ba411f410f85d2053a056c349015a053a037c8ad00de043a2ccc8bf0caa16620ecc1d9029d092e154824a8ce301141a8436f917e1c041b74095812a085a337c8bd02a20fb2136c2a904d9078645e8cc905820782336c0eb0a3218ba0a3c147039110be217843312aa22ca056c079015919ae0d386c706a5157e587855f037503ae17980eb081519a6129854e8bc722b407d85e28ccf22f40a3843b0219199612186648147028c05585de8ccb04cc10d41c1967607022adc4c3102502c604180b1148d150e2a1855a821f043c0a7466380ce053a330cc070811059e2cb83e08013059c004462998aa083a313c5a517e10ece62b820e865f0ecc2f2421194ba0cbc52d41fb83f60842069c0d31191182e04181fc8ab72fc4299cc070a9912b661a843e882716b45234223997a33446748319057a059c00485330446338c1604029805204fa040c08104310b2e6228c5882f7338c1654159960e05642bc862502f50db63ad841286cf17941b683668923006c0458238891f040c083855a824b0f3c0f981248407123c10141a5834a080a104c1a50921059e0b3820883f7059c0fd4409881212b22e9c409185d15362048c2c8337066c31440b5816a18a20e0cb570381102e576862687331e0c16487870a9a0d42058c5ab1169003e058800e823712242e941138226046a0bbc1770815010e45680fd008508ee03983988427316461a8c4282f705ec10940ef8c163372037c8ad00de03ba02fc23300be08ea1b3c3670691195e61a8c3e8ca701741154649889e10aa323c5b30b6e0502322c22b029e0b9c1aa456b8f0615aa17fc2ff076918fe3b886df0ed918f618c82ca83230644313462b980a18aa23ccc3f05ef0bdc23c43d994ba043c52d42cb857a088c0b383d904120b2c004440b817e102a1e5c3cb042503b615480ec8c73169c66a43cb8a760f2a31bcbd117ca0d841a14295957622bc4588acf09d20a5212dc29b04b518d624484008c670a6412d463196aa0702317caeb0c4d18b640b896d102504061ac8100899b22fc3cc84cc8c2b300c3154613917e21ac328825686cf0d9c2f2429583fa0bfa003c295000d14fe45a80b30a7d0c261ac8308846b246411a460b8626337a2ffc2ff162114ee17f83c68a670f64165452197b6)) (q (ReplayFast.packedGroup 6 0xc64094411183a2315c088420798aa081a223c44719c912f62d384bc8aaf169c66b44b38aae12f2241c55719ad11de6228c5a88ab310c25944519886316a1dac3b50905002e00584828777346c22842f39a361152094cd1b025105063568140848b091445942e38da222c211ac3c908ed03f629a83ba816f08d4459401181fa02da006c00d0021073608281cc81fb07ac1794041915a03f402082e28ba722f425186d6804f009c31744eb85a612c223dc3cd098a136434043bb88f6140c1dd8168874b13ac1b183a48ad316942b485d28bc329742f08a5a8bd32ccc33e8b3086d7007400d836a8563004c00a836a82db05b415082b0874b17a40c34035806a0edc17083a5125e186207fc0ff05c515ee4578ab909d615ea2ffcad70cd90c8e58e85ff116509ee14c832304f510be2c9842e8dbb308429946db8c2a174a36bc66707291b5631386d68a9b2f642a645ff8bfe1b52324c5ff05fd18ae45e811d0c911776587862a8a9b17742a6454386c2150a344c3b90ed90d2645983490d111246459801309211b661bf840a804b017401243cb91662c7417e83ca8daf0d84299455f85fa157a36acb250da70bf43004183830622c2301c5f10c05092e12588b2813715b40c3409581360252368c4a30d8107de45a82a3122a07da163c8b3058e08f22d5c6610ad210222bdc60b0a751536299854d0ad315a45f6403d878e15e200fc03d003e06fa176c349047a023c26940af915a0234026823f015e0bb220cc011027d10561ac85aa848b0ba420c84150af5032e12280ca88170f2420041eb83d6102c56781fc8d6f28c435b46cb85fe18040dd82fd08051b06458804d0542021235ec5450d4a115c55c8a4514620a3415746b7916a07f455c827f055e22b45228525041519b63178519010519a629d8519078d0db645c859106d9155645882a10aa918fe45c824d060507e625a81f888072c6c29d43ff880624a41ff463b91662c7417e862b964a07021f9c8bd02a20fca2fec7070c7d020e041840b159e182a280c2f30bfe140455c447f88fe1af20a1c1431179009e35280268a9b30242a645d39812174a204cc090811169660385d28937169424d45dd8b4a2fca0ddcb3d0375066e0cd8b128017066c00540b5816a2c4a25ac0b516290ed605a800a816f02dc1da43c7816e0f1a179c0b7162107ae0f582f288af07ac22b408381060bca15cc2b9117d06ae18681aa82ab055445b448b8c5622e2157c6c111690a9635b88b484bf097c45942958c7622e2136c1f10bb900461878010839b19641364107896a22fa081c103020d06e62fe88be834b130c33441918db61c3c0dc40b1816222c42dc88b502fe16b424540b1854a22c445780b102de16e414a40b1959e066c0c886cb168e069431880b103990a56567819b03222c543658b49034a18c40e682af052a020c29f8a44854b03ac5e886d10c4618740ba861f09161b7c3bc82a504e9122e5a488b5159e066c4568a470916020c0d2866d0c622c5429f82ae8da303ac5e885d70d9d1af624186bc82cb02440b246bd8d7a0692367c82b0dbe2052352c08308ad073658a8b11039903ae0758b4704121b3c36586a5148e020c33646cf959e066a366c8b3163a0bf434a42af91662c6c157869480f703ec03d80da8c0f0bac1a940eb8b7203aa2d5c2dd038903ae2d58545016a2d2410486cb0c0e03aa365c00b162a120a25ac7a3096916ae2dc85ab08ae02d40058b490412120c3368b148b571b2c0418a45148e2b3c0cd85ab16920824245c0b309160a6c21b46cb957205bc458448b963622cc005848b09060abc5838b12804b00940a742e383660b2417146c9915a013407646a7916e0edc1c782e083cf15b41ec81e703790e361d4838c80f3006c0098281069201e40f482208d3f22b4059829b0bc50ade45680b30085042e45884a302a2162c154804d0d3d041e08582b7020d00de01b803507c518ae2cb878707bd17b645a80b309f1140627488b081e307c40f485011165014e03f85ec804b009402980f08b6b16d445f426f8a6e16e413743c58c2a18ac2b483c4889b22dc1db844c8bf717ec353458b916201342518546805b04fc016858a8d8f16e445a42b9910e0ae41eb467d8cfa09244594555916201342aa441d883a08ca361cbe506c2129a340c393110e1a02360c16f04f11afe3d1818e8d7b138431846bb87260f5a1c2c6dd03710e0e1c2838304311ab63628000894b1ab42654439917a0ba421c83fc8937126c252856917e10d36026849f069907f60f581fc8a8f22c40a885468d732b5c3174607810616b4523429d8c0e0972055c5090cc901ae035823f01560e32148c291053a232235bc1e9050207da216c8bd085225c42164477861a11da34acb29167d00ae251802a86530ca45e8414986c60522338c39b05b60e320e7c045039e0722326c64d117d15c62b888b28cbb0bac2ec45638ac622c231dc5970f0e04c20a6c8b1009a22c40a685638946068a26ac2a709a90e26286806483a7074c31d88ae8637050418d838886e708ac251867106e5018e0e5869480b7016c0318562867b0d6419e40dd97ca037425345f5917e19742fa465f917e197c34b46b58d6a22fa2ddc4ab0b75097e121825e8bcf0d641af85c48a1f04cc2f344fd895616f223bc47d0a1d112e244847d10350e961db80350895) (ReplayFast.packedGroup 6 0x12ac377808f0f460d1444285bb0d8209540a98051085a053c18980a711720c0c34b8711033a196c32c8071052e016402b83910b6e1c9c0a04071825a01c41ff406580ca021c0df41b7861a11d416141af916222d42d184d1011e22f43d188ad054222bc442827309f205e40ba86cf035e1bbc14b85bd0756056c11188b9034e1a5c388819d060619642db813d026d06be45788b1115a22d415085a304e613e45188ab91692318445682a111720d845f28457160e02d4523808308fe129c2708631117a1e8c0ba86cf17a2171c3308cef115a013402e8b0f198e32cc34b8541159e16f40fe84ab0d160d440d7835f186a1b2c07783e50b4a02da09bc141026e1c9c0db41ab82fe0f4c0d543458a1a14242f584b885970b2c37142cd810a08ac1a842bb8b6e065215ac0b507690ace23e830d05ba0d6419f41d1984232cc3568cdf0fee117418284b10afa32cc16584410b1e0c9c3078cbb097e13c40e8429f880e24d42134293820a196415d41fb999232cc2c7860f015e0c9c3578368816f11540fd80b709aa133a143c5b30b6e0652142c3d9037a001416342618506146a0e5c4b1064e15f40e5425b91660a6c0f48019003615c448682c684770f2c31b41a18a120682119c3610cc1081637e856a839732ec0e54201828622e20ffc25b116902be65982c1015d07860ca82b88083339c02041cf87b2178425241cb8aae06e625e85a682cb06f41e34163858215ca0a6c445088d050e388856a821b12fc0b140ff8c1e043205bcc3508aa30fc23b81fa80c722fc44380fe800302dc2dc88b5000216b434f4001800202dc2dc88b502de22fc03184c30f461ebc3d888bd02a2128c21c85070396147c45640638a6e00042dc88b5016e0a64142816f117e081415181ff0402018c32688b880c70a640b788bd02a2128c45c81cf0e220dfc35d83f3080e0f341748062821b339c65d8cd1008103fe3808276816f22fc2eb88b300da22e2020c4b30525008e20b841c8003000432688b88003008c261804104c2008c2618041117e02dc45988b90e0206e42dc88b5053222f40a8800d08f622b41e683cf083224d4251886b053a101c0d382630c2608ec0f88233011e170413a829f0cfe000205bc0410b0a22e2020c8bd004603fc0a884c3117201041c9806d0b7222d41e783cd06fa02da07fc023098622cc03688b8816f22d414c8437089a02dc02c853c81631e6434d40af9976339c0f082f3044a04a4004406d917e221c020405f8c3a0a22020c06d117d008e45f80230f621ebc05785b90082141c29f88ac804716e445a800d117e22e432688bd015e054414c84a30e2201040dc8393110e09ac17584d900be008a057c8b91166161445f80af117e22e4388856a815f22dc388888703721ec43d783ad0c96118432688bd07de16cc2cf407585420532036c7110371010645c80410b0a22cc45f87010b7222d40bc864d04c622f4251843900da1ebc2b58075002a01141af8507015e14f414b860680eb22fc45c85850e0201b43d788b30c9a22f425185b9116a05f4435867b1226050c28b85b70bb501b645c85851166193445e84a3087216e445a817d117e21ac380867b02a2098c48982610c2606e412e826b0cce08cc0d382eb011e14f414f80af0eda0acc2e086d0808322e43268cc9117a22fc3888c21116e30d437880b117a216e445a817f19de2ae42a28b4905c20d841608c6100ea1e643d787b1196601b4086804117ca129c16980ff0a1a0dec2c18c4b095e15f425d83bb001204a418c8ce70c1e163c26785330b8e18c40fc8083148e16a42f140ff917e1e6445c864d116e0b8438883b70b7222d4489817901fe16fc2f140ff917a128c21c88ad0d3e02cc1438485090203fc00a852d015e0a5a086c8bf0de222e4388864d00ea1e643d887af117a22dc459864b110e118408683ef0b66167a036c8b7117e16e445a82cd071e14f4286815b0b06178c459806d1159010632688bd02a2128c21c82e1117e1c441db85b9116a244c0c086e70a6e141c34f8165117a128c242846509021bec07f80410a5a010c1a3826a82cb19b4143814f06fe140c1f682b501fe0d140b242878cda0a1a1f7c8bf0b7222d428388ad0166137418380690ce61662086c8bf11721c442b54075917a128c45b82e1076e16e445a817d122622fc0dc8393110e09ac45982eb02a2136429e810d0466050c03a80590cda0fbc353464d917e1c443d1864c8def30a41b086148de322fc45785b9116a06040bf85d70d9d160e2c188be83a30eec0e846e98252002233dc8bf03e2136433d82768dc730fc37143f587f20fd2372c2cb0dc718a40bdc60f19ce0c6425883270afa32ec25e8cd102f51b8605982788d031a040f546d799de0c62368c725000119a60bf81810d390bc617880da813714ec04d866883532b3c0d445e38b8206521fac3f50389076645682a100d203cc16481d88a3b167c246430986120e6c1d088c8828f072c0a3814e81ff178c45e84a3115a01342e9837f0726144c28e80ff07f90e3e45b83b7071e0b3403a853c81ff069c07f46ad986a11422d3c3bb0b4d07460e880088d03146435c466d80620d7c19a402781061464013462f897e12cc1608cc68c3332ec241445188aa30fc2be84510976163c1dd860f0b4f002467381d083f715f42c784bb0c1e0eec67381fb03a3)))) (q (q (q (ReplayFast.packedGroup 6 0x1be33583de80cb22c445a802502f2015c45988ad009a01942848be51462115c58380b500ae1b345a48631116222d4012816f115e22f401787a303021b3c5e885c711660bf458e8a471572020c5878b250c022f641f2856906c20ad410186c30cc231840f48cef115a01346638cb300de0d44345835f0112006428780ef117230d413280b680cb0c2c032402580ae22cc45680250b4607fa012c3611462115c58380b500ae1b3415a8b490c62080c3618be5005e22b401283070dbe2f442e38661186a22e41df83c118c222cc45a81e919de0bf458e8a47198e22c46598ab901062c3c592860107ca2f642b480d3157200bc01283070dbe30d445c8c611462115c58380b500ae1b3415a8b490c62080c4598cef163a331c65980c1002a006407780be818332cc63083611462115c58380b500ae1b3415a8b490c62080c3618be5005e22b401283070dbe2f442e38661186a22cc17e8b1d148e2ae40418b0f164a18045ec83e50ad211542be88b9077e0f0445a81e919de22c466380c10dbe2d245238ab901062c3c592860107ca31846598a31002e006c00284cb01de133c2c7817b187e30ac31b8579078e02a40de40c180820a9c06084cf04f2163c141827d0c1e0bbc25f8ce706320af4004812881a722dc60f82a7018230a42678279187e163c0694041996631841b08457160e02d436682b5169218c410186c317ca2f442e3866111660bf458e8a471572020c5878b250c022f641f2856908aa15f445a8cef115a331c6108c29187e11dc2c780d70d660f6402483cb0c6e10fc02040d78a1207a465984cb0b8a034e0bd828304fa0bba054cacf0af5009602b88b3115a00942d181fe804b00bc45a88bd0f4622c4456805711660aa402688af004a1bbc18585bd0b76052c032402580ae22cc45888ad0552013403783510d160214012406580ca0a5a012c8b3116222b4154804d0a6e0092044c8b3116222b4154804d0b460092037ca3108ae2c1c05a80570d9a0ad45a48631040622cc58e8ab9115e00bc63088bd0f4633bc6638cb3095616f436f806f002a006407788b9186a02fa037c0a917ca28c422b8b07016a015c3668b490c6222cc17e8b1d148e2ae40418b0f164a1804313802f117a1e8c45784ab0b7a1b7c5e88bd907ca15a445882b504061b0c1198c6119de0d8445682a9009a331c65988b9186a0a9c22a84cf0afa163c307806f117a22c402b88b51172220c5f28a3108ae2c1c05a86cd169218c445982fd163a291c0418b0f164a18043138bd117b20f942b482b504061b0c119802f18c207a43d18cef115a0aa40268cc706b202241aa8c2b034e18dc210842b0af2054c0978285078d01be03783c70af218dc6158c3f064e05ec0868cdd19be1fd40a48acf009d02fe3618be505fa2c1c5238083161e2c94300862704662f445ec83e50ad211542be84bb017e308415384cf0b1e183c6738319057a002409440bf97ca189c5ec85690d8608cc61486ac81532f945188457160e02d402b86cd169218c445982fd163a291c55c8083161e2c943008627005e22f43d188af095616f436f8bd117b20f942b482b504061b0c1198c6119de22c445682a9009a331c6598c2118521ab466e8cdf0fea116c0a4806f00920f2c31b81d1117102266598017003622e40778c3509960b2a017c057116200bc2dc80be805f22c42f98ab90b7231845188457160e02d402b86cd056a291c0418b0f0c76080c3618b1d164a22f43d188b1093e11f445688b305520bf40268cc717ca32cc45a8b4903d21804313823301120f041df8307117230d436f86970e2216745e883e50a1a2f642b484550afa03fc170868f196631845188457160e02d402b86cd056a291c0418b0f0c76080c3618be5163a2c9445982fd169218043138233115a22c445e87a3116a022461a83070dbe2f445ec83e50ad211542be88b90e2211f424f830d0b3a143434b888307820b240f482a9009a0b8401782e108fa0c3400d82c5015209bc2388404805f075c1e385790c6e30ac61f84770b1e010421f8c2101821cac137826d03b21034238853504fa03a4017866b0802034c06b823881ff318465988b7183e0a9c614826f04da133c61f853504fa163c19382ef01fd02fe0b888b3115a168c0ff4041998e32cc30784bf117a0da465d8cd109e201041798cdd19be00243fb8129060a0534112408988fa127c18688b303d222b4154804d059e1a2c1af8349011207a423e88ad05520b84284868f0b8a009413380bd017e17da044c8b70e0e0c5c286808902661a34347825f07fe0c94046847105f606aa044c1e9115a0aa4026822b004a016c05e80bf04ce06aa032c57f01d9015e2dc88bd116222b402b87a3026a121c45a816f04fe00cc0bb82a1009a168c157834500e207d40f984d700ba0a5c16b864501120fea02bc0570caa22f434b88b880af22f403888b1117a1e8c45688b5054222bc442804d0b4601a4268805d011e06bc0db80650dde0c2c2de8223034e015c0ba853d0d9e0eac0ad88b906061a5c388819d027a19642db813680cb22c445688b5054201342d1805d035e06dc45e88af025a099413488b90f460d1434b85410b7a12ac1a8822b0266019410f412d916222b445a82a1009a168c02e81af036e22f445788b90f461a5c2a084fd059901c618385410d2e22e202bc1a7117a) (ReplayFast.packedGroup 6 0x91434285130bbe02341c440a99966318401782a7004a22c42d688ad186a0d845f28a3108ae2c1c05a8ab903d611fc25384e10c6222bc01484c3079204940288019003a02fc41580a8817f2f442e38661095e15f40b08cef079a15fc52382c10b3213440d3841b011e332425d83bb001204a418c8ce70c1e163c26785a507ca010402f8b1d0bc2221c31f40b98b7222d2046c27d04c100a601485b9169100a601288b1024a00bc2d688ad186a013452382a70e0e31845188457160e02d455c81eb09c222bc1b084a305822f94659847f0c62129c05c80150d660f641af808d00be012405b8bd117b2189c1f2857f0b5615a425784cf0afa163c2598003060e16dc2d986ef0dd606541a982b911660f2c0a881e90c6e30ac61f81cb19de05fc0fd80290846092a05cc025116200bc383805100321374286819d0ba60e4c18b85b30575000e2d688ad094601341af80b70afe22bc00a808d00260a9c6308a3109a20dcc1868297045a000a028c5ad115a0a8438384a30b6e14dc2d98089060e1bbc375863d03c2096a001c8ad186a133c2c783d900060d845f28457016a2ae40f5847f094e13843188bd10b8e198467782a1009a291c251859900d2134407681a700a2023c58d863f078e17a42bc8637185630fc0bd80b9037d023645682a10a6e17f404282c90111011621a848103bd00be45f802f0b7222d2017c5ad005e16e45a4402f984200bc1588be51462115c58380b5004a22dc0d08ab903d611fc25382d309c218c404688b102fe33bc251804506be02dc09288af18c21acc1608cb3115a291c1ec857f00be30d404286d507ca1154614857d187e11dc2c784b307760024094831919ce120c65d8369087e18dc5678158811b02fc2dc85ad184200bc1588be51462115c58380b5004a22dc0d08ab903d62d2423f84a705a6138431888b1024a128c022835f016e22bc1608cb3115a291c1ec805f0daa22b445c87110542318402284a30afe00a40ad808507ca30a406083070dda1bac0f088b302a2023407b81c8818322b461a82a1008a005400984a306e61664034830d00a233bc0e480b908a102fe2dc88b4816f0bac185835280530a5c0144085915a0a8436f85d7060e01a436f882b0a160082027c04f116900be2d6802e80e31c444438166805f16e4017405d88fa1b62017cc2106c22f945188457160e02d401288b703422ae40f58b4908fe129c16984e10c6222c44568c35117222fc52384a3058232cc630871100e233bc02e83070dde1b7c37686eb17a2171c2998085169222d401288b703422ae44568c351172142461082c119661ac426e84c3057222cc01781e91992105c11b4085899618f4267856d0b1e017c23c81ca80bb22c401288b7115a22d42d1807119de22fc45c871105422d240d08ab9186a0b8402685091842128c1608cb30b32022402e82e90d6210ec09984dd07f6130c20d8489199202a4017888707ae1504285808481531b7c28580b680e33184610836117ca28c422b8b07016a009445b81a1157207ac5a4847f094e0b4c2708631116a22c44568c3511720b8445f8a470a120b0465983c901520c3423e84990d262f4420583b103ae132c2e3825b00be12bc29983e50afa133c614858f187e12cc1938cbb0aae02bc03884110b3102de171814e815322b445a82a1024a013428483c90dbe0c1c05484f900ba118c30140a9817a15fc18a865c811322b4026859900ba043a012c5ad004901962a0858880bf2c1c55c81eb161e22bc00880490c0214bc58386cb0c020afc1d240579056017c3674041960e291c0418b0f164a22b451880410c0206ec002820d07b20f1a027c27f055d009601288be8083020c5878a31164a18040dd85e902c900f60f88386804b16e4012402f9462115c58380b50d9a0ad431882030d862f9445982fd163a291c0418b0f164a1804313823317a22f641f2856908aa22b46148c3f08ee07bc25d83bb001204a418c8ce70c1e18a41d981cf087e012411d40259462115c58380b500ae1b3415a8b490c62080c36188b5117a00bc3d18cef06c222cc17e8b1d148e331c5f288b119663184012816f030222bc55c86cf01062f4458785c7164a198430083e517b215a402088b7183e30a445c8c35054e115461f84cf0afa18a4193860f02f6043466e8cdf088a1fdc3fa843f037a00f431b4041916222d4012816f115e22f401787a303021b3c55c8c611462115c58380b500ae1b3415a8b490c62080c4598cef163a331c65988b9186a010400a801901de02fa020ccb318c20d845188457160e02d402b86cd056a2d2431882030d862f9445888b5004a05bc45788bd005e1e8c0c086cf17a2171c33088b305fa2c745238ab901062c3c592860117b20f942b488ad00ca30d422a857d11720efc1e08cef198e010415384cf0b1e183c02784cf0b1e2ae40418b0f164a18041f28cb31462005c00d800501de05ec61f8c2b0c6e15e41e380a90379013e04486b307b201241e58637185630fc193810d159e013a044c8b502de2ae445981e9169222b415482fd163a291c5f28b0701ae0b1c0a78c3f035a15b46158ae1035101065f28457160e02d43668b490c622f442e388b305fa2c745238ab901062c3c592860117b20f942b48361056a080c361866118c233bc6638cb3184201046148017003630fc26580ef0dc9)) (q (ReplayFast.packedGroup 6 0x22c40d482a90f22097c0ae808f002a331c33b858b0b320be416480ec802b000c01e88bf0cde2f940ca88b305fa28c422b8b07016a1b3458e801d159e056426481c1117206ac5a486010c4e0d841b78c210a6601d45e884ed09de01c415a82030d8605844588c35035e2ae40fe86b1079618dc0d08215087e30fc0a280150f221c442ce850d0d2e07c441381a90552044428787bf040e0a3c2528575022a0f9c0ba8641032d004e00986ef0b7a31842ae80d7106620dc2c783650f0e1e046638211148e078c08884430109004e03a81a91162000c01e88bf0cde065400e88b9035622d434b81f10032000c2518013045602e402f4019998e30d4001803d117e19bc5f2819511660bf45188457160e02d43668b1d003a2b3c0ac84c9038222e40d58b490c02189c1b0836f184214cc15a82030d8604340d78ab903fa22c45e884ed02ca13bc61f8c610b1e0d940888177003102e621185de80eb000c0ca801d007a22e445f879101721b7c2d983d0803322cc17e8b07163a28c40ac84c90c022f942908c610c6e0064060807482ef06cc193401997ca22cc17e8b07163a28c40ac84c90c022f442768c61054e16b41938a47187e00640bb41b389961acc1e541af832a0074001803d117206a44588697035607c42d1804e807b22fc2dc81a9116222bc00188b90e2200f42d1804e8357209c3c8840f0cbe17d4375851c835316b44564165899e01c41538164834303040388c3f041d05ee267817a832b000c45c864c82f715f42c7816a82cf044430c8cc70c5e0b040b341778c6e03020b8c327042a044631c84bf025e002409481370aca051a078c0f10bde04420b5c60f0966059e09781370dd1059661084ee82c330d408840f9917e03e4149415988ae1a04458414d91621a942ff414b99d20bca0a3cce90dad04f66748224826f339c36b4135997a3342097ccef077504b633084548223102422a410d85a61152085c661095d03c620484b081a70f1461540c18c2a30aa036c06d116102fe0f088be80770acc1bb4027807622f2008c027159e082c28088b105fe14640084045892a0dc402240038b72000a046c8bf10b6220418b4085986a044200cca31157207f458e8b07003101d6610808480db22cc0f4829902a2001411e8349011e04c2009c01304b5018e16d83088043128c13540039172000c2d688ad117e1c0445a88bd0286008400e8865099a1e6407888b304ba0a6c11b84910456017e459829b1162162c27b84a3009a05440bc80b7049604fa010c8b9117e050c00185ad115a22d445e80211166035c45f870104c61bac3234021917e21ac32580628007308445c88bf02862f941b08b491462115c0468ab903d612d41da88b500da0084001805f01a62f4410484a705a601d46778cb3117a0b046308cc911622b3c25181fd01ae1bbc37680c103f218c405f83230d661ac412d863c818316cc06040d79162162c0bc829b09ee1c442ae83070f0e1664175857f0d9204fa069c8af0b6e16cc069408d804222dc0d088bc80eb017c45e806d017a22d202fc5ad1159008645c88bf02862f940368c6118422d2445a8cc9117a28c422b8021163a01d40868cef00be01d445f8799116a22e40a1802100da1c4445e88670d6a09740f886510c9e167c18388b10b160544125812d0b31017e58382fd016a0ad434a863104061b0c169810b115e2ae40f58b0f164a180436a805f01ae023428a40d787ca30a403880d7010a18dc61a8c3f064e312c626856f0eca0e941e58acf03f904b6175853c821b01b445a8075117a02f645881510aa901d62d688ac80db01d445f88b9116622d4010806d0005008645e88b9117e221c38880e90f32112432c865b0a821eec2ae82c90f0e008445640759172050c45f402d9162196432d810f03e2221c38888b50f3215042ae83070f0e16641758021104e22bc01680bd009d0086458859905d6069c02682a10a1601d42bf810d004206ca087c60d0555043645882a10b3e122c28582e30111009e01388b0805b22c40b780750afe00b207fc17f046900ee447803a80db22fc2eb806c81d322fc07483d681ef22fc3cc83d681af035c0b140ed8fba0f7a074c96f04ed035e2c782150c7206e2069c8b1009a22fc36f864d032a20ac45e83dd0a16151a060c8bf032a01b205fcc2117b215345f686f70d5902be45e8cc9058212ec05740b98e2e0e12054c5ad09ea09ba04dc3270a920212046c1750b15021622082d080e3195c23b405f986a1152028c67d09c900ee45e87f102d500ce03888b8804b17e4012401d800622fa00cc5790032001400e402f8b361002001c003028622e2012c61d0399006658388b3163a0bf400c401d957228c42bd81648033026c2bc4003917e000c2dc88b4800722c40128003005e16b409a816f090e09fc01984a3115a013415088b900a2006400e814680530bb44594003817222e400185b91691000e0128029079233bc01788b10b5a22b409283cd0afe130c61a8a47054e1c1c6308a3108ae2c1c05a8ab903d61384457836105822f94659847f0c62129c01d86b307b2021402f804917a22f6431383e50b5615a426780030b1e0c1c0e585b70dd630fc15c823b185500ee0128029126a130c458802f0b5a22b415087070946014400c801d026602a41e083070b6e1bbc37582b9116607a4121803b0d46) (ReplayFast.packedGroup 6 0xdac35986b1099630d4630805b001622f41bf84a305d200140f881e911662c6c2c9815d0992069407b81c107da32cc200820302a603742198103023e171c29383e117a20ca418f8378800b009445e84a30d66025400d837f117e051c02d8013004622dc03f802b115a02cc15084e9115e0e9400286b111720a041b18ae101ae014c11080510042130c1f586cf01461bbc1838088804322f417484a3023a03d401083ed054622cc0a9842e804b22e40128711117d00962b588b8804722e410288bf11721bf427488af06c62b8c57081d3049a2b3c0158a47029a22b41508147012a006c1d282bf0d6603bc1b586b1099630d4630805b0026190c55c8b070a222f9407d8697033a1afc071836f11061e8c42e886101ae2f440758cb3049e064c11885b1011e2c7401284c90b8e042c2be812b00360dfc3ee802301fe206a095ccc702d6163c26786db09da18043438b4881f71ac404a801b00b6004c01588ad11721bf405982a10d6622f425180890c7a0b24377855c805713a4457809500360e9402d801315c22b8c1b181d30d66006c01588b90b221e1c12686fd06da06341f081a7117a0e4c1bf84a3080e054407d402b916e0b7c284807f117216443c388bf0e2200ac45c88bf0e221e1c019816102aa16fc0328688805722cc1db852b02aa029c067818d07c222f41c9802a81f722fc0ae88b2812b051c02d801309d222bc1b18ae315c2074c3588187029201e445988bf117205743888295115a0a8405980fb00d20134164809481c7004c41586df0d3a188c30e80e30c0a22b406b86bf117d04760d681b107d9042645f81f103d20e5c083c161116503fe244818881eb22f4251843881af187c0ba806c814b1c4445f409591720cc4098406d85021b8202dc8bf00b61c4445c405b80b605fc45f80a50502025445f815d00da22b42f68107117a03fa04ac095116502960018171031e02a204ac1e9025501b645f80d70a6e0f5c02580f480b722fc02d86e700bf0aac45c405b917e13a4457836315c62b840e9805b0592017c04a81a7069601b405288b9117e11b40bf82990b9a068c18e8153027610b2052c8b302ba13cc08e83df115a0e9404780b301f60bd204ac05f00b60b2445f846d08e611c40bf84e9115e0d8c358809500be016c16488bf0a7214d40bf84e9115e0d8c0a38ae315c2074c0ee81090d620a042d688ad01660a840268555077e22e418e81531192029445b807f06ea22cc198813107c2055c08f84ad0865025600188b9003a15743d1869704d6209c408880b0a8222cc04a85ad11590256026858b058a057c04a40a5917201342dc824d0a460f8419888b280bf22fc38888b880b711cc02d834d0b5a22b202dc163034e22fc2368473028e1ac4036805f1172069c45f84e9115e1e8c0c788830b3a143402d801b014a0e941cc811c80bf22f409282e905d60df40c3807911660574245805f1159016e0a3828109d222bc359818702921a4402d8295116501b645c88bf15c22b8c27488af0c860d8c28886b3000600743d188830b3a1a5c42f885b049e157408e85411016055c036862a82c722fc38888b8825705fc13d81d480a3092402888b2812b0074001844f117210ac09584e2809722fc0b08698804b22cc17e8b1d160e1a9405a86cd004900662dc88b500020a0403f81610032012c049850d08921c4445c404b83e200640b080f70e2222e200cc5b9116a0004140807f02c204cc2848053042e024404a807703e2096402581f50a1222c426187a305b222f426b853d09460062025c16300020a0402981f111620584025817d038e0a8421888ad0b2e22e20b8c7a3000501de0438077042d058e03f809309ae17441cb85fa828f000409b40918122051a0b0c8871171057644388b881d72f441b080eb094d052e26b8551027d04be0f480d4804b020c2ee40098c7212fc09780250011051e04b8216828b07a425b413d83e6186a064c1730191007600e81379172193400141358a420d8436d409b813622e2094c67902f5040e33c8533020504462408674804b04a409b8025028d000600088b0820715f4267858f117a3324160816a81db16cc15d40d78f5e1ec428340c18ac20e52046c4130c15017e11f8068802b00542bc404f826a12fc0a5804f0011009601284e6809f04a409e8ce3088e00960b18cb28017066c00540138006065400e87910026009437788bf110a22e429486970e2222d432d8449116216b445682a1009e209c2de848d0cd216ec362810302a61edc0168428809f000c45c80130d2e065400e88b10a5216b445681f1115e168c027403d8daa13b408684ef187e11dc3148170804b004c0018195003a1e4401e808d104e1b1c45882a1117e221433780250512112407b804d0a82196c2de83070cd21234255822300be068c0d38153091e1edc21640b98ca60d42046c5b9115e00f400188b504fe22e445882a102de09b434b40858c9201d636984030375017e458804d0bb210942b1403d8b5a22b200cc04b038500561b582b10419004e0018195003a1e445188457160e02d415a88b3163a1b3417e81a9117200f456781590992070410181af157222fc0d587110cde22d45a4836f0b3a02345f286c30c02308442f83610c4e14cc03a8bd109da058427780710026000c01e88bf0cde065400e88b90d2e07c444187111166))) (q (q (ReplayFast.packedGroup 6 0x1a4420a835905ce046c2ef400391620d8400e88b900060dbc61088b70b7222d4052800b01c609441eb8177026e2c1c0b18b49146202f455c81eb08fe00442708631093622bc2d688ad0542004c0bf8005005a331c6308a470b6609b4054828f00be2f9436a803701962f4427684ef00e2163c10a882708c602e407f81210c3a0f8c08a80390b9e30d419c8a5d187e0d7c02484a507960c9c31b804e817316cc02f85a30b5a22b40268013093e05dc2dc88b5054205fc2cf813b0d8202e2027c639087e111402740cb8b6616dc457801d1172000c0c88577105e0c6c08980ca80bf22e40528003003a038c12883d7005a017c08786f5024606d205ec5b9116a004c2d688ad003a22e4052827f02fe0a8400180e304a209b41eb402d8b72064c2d688ad017a007445c802d117d02f645985ad115a004c05e88b480831b6c07840118b5a00443008625008101f645b807d0719017e02f88be811303b445f4055857622fa013c201117d004600885ad148d004604488ad026e2c1c001801d01c6004c45c8a3111622b3c008815914b615b42648b1d163614a415488b5000a07a40bf86490d6e182c06f80e115720f6c12b81e7004e05dc02a4089826e2c1c51885250021005627685c7186a0054044408586860212058c0b1116d022661a808881e303c401b40d397ca019a044c36102c90216069808880cf2f442a14015960e02142768135002a019a06cc0d9117103de45c86fd031903d623e841481cf0a7c45e40e5803222e461a82a7025103761158399117103661538212819704841f140c980320dbc45c4095852e025420c40c7821a17bc27540b7894602dc09284188163307c065409b803a067a045c53d00d9022661f809a80cf1b6c0b24059821604b415386dc806f308461a810c804722cc58e855e8033022400988b70046006445980ab03d216e445a402381ba004c2268567004607c41eb8161116607a407b40238116039c04580890026032445b82e1076e0164296811101ba14ac284807f050205ec02980670162036409c822b067a04040c783a3090a00cc45985e50522031c06488b700260edc0808489004622bc170852b014e0a04097811b074e0d5c01b80e50549039e2e188b48117022400980c9116e0b841db805901ba14ac284807f115a03dc14080b30116019c051822b0202029c244811b074e177a02cc013089a1bbc2b38059129209d202cc8ad002622dc03f8509019211341db82e101ba1bbc187892f061603dc14080e706fa052c0458059102a122419a80f5116103de2dc88b481eb22b40268013019a0bd206ec10301ba191a064c023115e022400988b70dbe22c406488b5020a22cc0f480ab00f204f42618581023a03d445c814f0a6e03da09ec0c9116a004c14086cf0a6e04ba08ec0a5117104164588023115e047402bc1610026032445a82810dbe20ac02b850b07ae16b413685d502ae22b2064c6df0192136a07bc0430ab9039e140813c80571bac0158064806f22dc00983b7004622bc30f833d0d0600da021c2c90f0e010a064c10301ba154a015c10501ce0622011c013089a16d401581491166008c29b80c903e2065c07f80fb1162107c009828d01ee09e4456877904e905262dc802b0a6e065c07b8153116103de0b98148819300ac29b8197116203dc45986df019222e434b88bd02a6170c2c588ac82a718cc45a40f78b6a058407b402b8b6a004c45b818b116a054c2e485cb00561a840b083d51166051c19d418b802622dc00084df03d216d44598161034a062a0cbc8b7002600d20cac8170c5a156c31a419380061a5c45c418f8ce222da003c241000d012e0258002829700040a5418982c20eba0a2c145116901960b08064830f0a7445f406d80da22d200cc013003222fa09ec001027905960b288b8808304dc020417b800208720bbc30d002501e6000807882eb000458380b503361af4566417188fe1b0a025c8bd00960ff20b6cacf028e2c1c0cd4001800204da0b1c137160e28c422b80b48143028445f4021804222fa032c065117d05860b088be8193032445f410f821e22fa02bc057117d00ce01988be805300a445f4143828622fa0afc287117d057635f88be82af05b445f4153844e22fa0a4c515117d04fe26988be82770c1c45f41318cde22fa095c231117d047e0e688be823b175c45f41078a8222fa081c7af117d03fe32c88be81f7196c45f40e98e0e22fa071c793117d03763d888be819713bc05dc8b9186a0a9c22940b18126198a051c0930d51028645680b3047e0c1c034408185ca0fe4040408b802622c406b819e80df0134047808b04560e64037409585ae0712044c001026d016e19780ca80a31bbc0d386f30bbd012e000807906fd00be45f82530b3900ae2c388be804b01cc3084023917e1e64025402182fe06040b780b1115d001600288b0801722fc0f881e9020e03a2002c6b11172051c02d8013050213a44578ae315c2077404a801b005622b40598023116e01fc09e82df004a013445f8711000a1e8c35f80d700a61b3c22683b7001a08ac29580a7019e0e6c1d0800b01420fac09f80bb00b21bbc18384d08017002c08d86ab104e1002005c5df069e1bbc1e080b1005d001645c88bf0e2200945f28095004622dc16f8c21028e2c1c567819b0056291c0a684e109d222bc00d83a5057e) (ReplayFast.packedGroup 6 0x3400f82f0801b000c00588bd00f20064000807f03d20a04308837f05be0ba421c819501ce130c37d8393030e1cac2064007800e029445c40078dde16e45a4800d001e22dc60f80110dce1b7c003800d094622c2003c8bd198e10f4458816d0d9a18c406980c91966002c00185b9116a01e42548497000e2f940758c6101c9001e005800319ba337c077845900620d7c003801c8023002c00185b9116a01e4006849d09261bbc00081e9050211f423686df08de11ac008805b055a088406280c300760cdc093837c801f003c001800b0b7222d4000807f001a12ac37781e90502006437386df076e142402986170156088417085e7115e0904088852d038a1844242848907e222e400988bd002e0c042c0859d0d2e22b408b872b01ed004e49684a100c5003e2dc88b50dde1b7c001807f0072003a006c6e70019003e001800b03d20a0400080f50c210036001800b0dda16cc35088b90dd602fc36f86ef0b7222d400081e90502006c00688b7183e005400786ef0dda1b7c2d988b90dd602fc00688b7183e005445e85b9116a1a8400d80511162002c00185df05d216e445a829b117207a4026839902a2004c01483510482091c018804507820072007ca45001e000c0058be50b722d2445a8001160e1a9405a86cd0c62019c06c80eb186a22e415386790772318429b858f06ca009405d82f7004622c40418299157205bc21b40258016000c66481e90502000431c8009015e11f42ca802b0389003e007802500e6105421c83e907d60862015c3f701010096001800b000207a414084c1001e00c4012401d8ab2130200ac00b000622e415385b9116a1a8400d8be501d62f441b08c3500022c1c0f48005169200bc2868665002a02cc29181750d9a22c45678c610c62007402686bd005a1ae41c08023016e331c01e4015800622e41b78cb317ca03ac61a82a70cf216e40008b071692291435280b50d9a18c403380d903de0054001800b0b7222d41408537028a22c200acacf029a008c17b8c3f0c52059c63080ba801b000c00585b9116a22e435080bf003601e458e8be501d62f441b08c3500022c1c0f48281000a2d241db80350c1214241708053015622bc55c80190a5a0cfc1fa80ad030a151407783eb089632cc05a84390d9a00bc00688b1159e18c43958a4501ba053430585c70256008c29d83cb002a01643ee84ed026a18dc0f78cc7034205aa00dc00300160d6c1ac835d06be00040f4828100f21a44115850d0a0a13fc18b859d05220e4c1cf88bc801f000c00588bd03d20a0400080790a621304262803108721a44060850d0b19002e00585ad1159002e001800f0092010400082811166058400d88b7003201fc01588bd0a12024c03b809103e2002c0d284fb07ae17c4406880708ca117c2a5402b80060104000801b116e01fc0078049050200ac286815d012500ae45980490b0212e200dc003001e01040248001116616e4099801b005616040ae84b90a1a086c04b8087006e22c2015c00f116616bc0208049117a00ac0f880330a1a022425c4037800616040598281054201b40fb8181102612ac0cc81be8067000c00082810b72024c26e8073079a22c404580028057003c45985af117a10ec099804902c209dc1eb850d09860ffa00dc8b30b5e04cc0248161087a041c01588bd04ee130c21d850d07fd003e01388b1009a003c024801b045600cc01b877504e900ce001801b0456010445880331166003c024819f016616cc02a806500ae042409d80a101ae01a416e8815019a034431040378006012402088b3087a019445e815b016d006e00188b100820124459801b0b5a16cc03280a08067000c00780410b7222c40bf806d02be0422008c003077a00da007c003001e006402085b901660124140800b03ee0a84458400f800601040008047007e0cb419983210656003c45b83b700fe006405982811166142422688b901fa14ac0198003116e0edc020852b117214242dc807f003202cc0248281116605840088155014e033c45e840106ce0f4c2ef81f508d2119c1384033847e0e2c051807d01320e7403084d7006602740a180030166177c079849d09260792023c003116e0edc020807f003202cc140807b01b60e2c16d830d000622dc1db807f0032142423e806b0681003e0078018807f22c400185b9008222dc1db807f003202cc02488b302c205fc150804700da16840f8800b034a0b5418882770a1a182423e852b00d600fc1d48061006603ca024c0a5117101062dc88b480730f0c00140378a0a05a200bc003076e0032003c0030516076c08c8006802708bc047813e8023006c00b82dd00b9003600688b0801f000c0c1800e801b0044001800d0b72148a008c011002600b445c400d800616e445a853f001a05e445c802d03da131a016c0030b7222d429f816f115e16040c086cf17a22f945a48147160e05b40028acf03d202cc35e86b909c218c42e380eb1572318400c836106de0234659864900ea13b402086db0afa000c00c836f19662b3c04685b5033a1a5c2dc88b5050200145a48581160e30d406c858f02ce02c404283830e660f2c09c843d023e03ec2db8140803b09440374013800616e429140118b72000c0f68147116a148c29f828103d200640b7818102f214f42c080e9115e0a5c367852d1172000c2c0819d0a1a)) (q (ReplayFast.packedGroup 4 0x2b3c0b68015198e14dc35e8011086e1ae4659816f0cd213840b888af105618c45e880d306c2031c2be80090006002c2dc88b50532000429b843702de22bc0078013000e19a441581e9001a122403c81790b0222dc074828102c203e425c83d70a1a03ec332822b012a01cc1108229070222e401688ad04ea170439681408013008c17b84ed00e2163c0588008802b000c2dc88b5002a005c05988ad0f0e22e200bc00b0006005416484a3001e004c2c085b9116a0a6400688b701d2001c00081e9002210dc04d817900f216f43ed83170a1a199406e82970d921e1c45c4015801a22dc07480070ab9004e00688b701d2001c2ae8003001622f42dc88b50592004c45c8787115a02cc29f86c90a7a027c32e4013859216e400987871171004e001800b117a128c45a88ad056e14fc0f6817d0a7a1314175804a8023000c00588b50532008421b400f8016000c2dc85230b5a22b2006c003001616e445a82811162003429b8144801b000c00585b9116a22c414c800100fe07a414082210a6e10dc0be88b9001a003c00882c90f0e22b436480170a9d004600c80e9000e1572007c003001622e400c853701d2001c021855c801b002c00188b90b7222d4140800100fe07a430b88af1162006429b80d501d20a64003878302621a2445e81510946) (ReplayFast.packedGroup 1 0x9c458800300162f94630800f001a307c45b80070b7222d40008b0703d200145a482990026)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080000000000400028000000000400200440a0000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080000000000400028000000000400200440a0000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080000000000400028000000000400200440a0000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 79, 86, 90, 101, 114, 155, 157, 174, 219, 235, 250] 0x4000800080000000000400028000000000400200440a0000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
