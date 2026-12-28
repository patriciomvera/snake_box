import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1aa33462845)) (.fork (leaf 0xf21642b849) (leaf 0x128820))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e27c4888f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21b43582d) (leaf 0x13683c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1be35c678c7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19e32c6384f)) (.fork (leaf 0xe61ac33863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d632c5586b)) (.fork (leaf 0xfa1d42a835) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xcad8e240)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a23346584d)) (.fork (leaf 0xfa1742a84d) (leaf 0x12c828))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x5b036)) (.fork (leaf 0x1aa2744c895) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x10716f) (leaf 0x125643274))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbbd702de)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba35469855)) (.fork (leaf 0x1ce1bc33863) (leaf 0x133836))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xba16c2a853)) (.fork (leaf 0x1c22844f891) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023c4768d1)) (.fork (leaf 0x20220430841) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xd9dac248)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d232462889)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023e4748d9)) (.fork (leaf 0x1a22c448889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c237c6b89f)) (.fork (leaf 0xde1ac3384f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xb2d5e2ba)) (leaf 0x1622b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1c2344668c9)) (.fork (leaf 0xda1a432825) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x720dc1a833)) (.fork (leaf 0x17e27c4b81f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1021e43a869) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd259d338)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3346288d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1322240c809)) (.fork (leaf 0x1b22644a889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f2fc)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1d21a432849) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x19623445883) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xdfdb824c)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x109159) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1b43282d) (leaf 0x13783e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea1a432863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1be2844f897) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfe1dc39837) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xced96242)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1a23346284d)) (.fork (leaf 0xbe16c2b84f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xbfd782ee)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xd219c32849) (leaf 0x10de14426))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c440871)) (.fork (leaf 0x16629451883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f63d4798d3)) (.fork (leaf 0x13224444809) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xdcdb224a)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19e3346584b)) (.fork (leaf 0xc21742d81d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e63ac738e3)) (.fork (leaf 0xde19c2782f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb6d66234)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ae35469893)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xea1942a845)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021f43683d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd5da4346)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xce19431843) (leaf 0x12f82e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x13a2540e815)) (.fork (leaf 0x1762744d893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1de3ac7186b)) (.fork (leaf 0xea1cc32855) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc758723e)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1622bc568ab)) (.fork (leaf 0x1622a453889) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e638c59873)) (.fork (leaf 0x15a2744888d) (leaf 0x144858))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe2dbe24e)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1b21642b819) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19e27c4788b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b43582d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1da3ac668cb)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe61ac31843) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7a0d416825)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xf21dc39857) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x121892)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ba3346584d)) (.fork (leaf 0xc217c2d857) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x79072)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1021c43786d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xbdd742e6)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ce1bc33827) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xca15422843) (leaf 0x20238440861)) (.fork (leaf 0x1822844e891) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x14624c41803) (leaf 0x1428d4))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xdbdb024a)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1a625449883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe37c6789f)) (.fork (leaf 0xde1ac2782f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb4d62234)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e234466891)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xee1cc1b833)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd45a1246)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1da3344684d)) (.fork (leaf 0x1021842e851) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e2744d893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d239c54869)) (.fork (leaf 0xf21d439855) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11f80e)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ae34c4b857)) (.fork (leaf 0xde1b43582b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63cc69873)) (.fork (leaf 0x15a2744688b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe0dba24c)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1b232463889)) (.fork (leaf 0xbe16c2981b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16224447889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba3546685d)) (.fork (leaf 0xe21bc3584f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xb0d5a2b2)) (leaf 0x1d62bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e2344678cd)) (.fork (leaf 0xea19431845) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1dc2b837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xd0d9a244)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3446684d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12620c09803)) (.fork (leaf 0x1422644b889) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e61cc31853) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21a432829) (leaf 0x1348b8))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1662ac51883) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19226444809) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x12681c)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d633c658c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x7)) (.fork (leaf 0x16a2744a893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e639c718c3)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xb8d6a236)) (leaf 0x1622bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635469853)) (.fork (leaf 0xde1a433827) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbe16c2784b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021fc3785f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd7da8248)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233c6388f)) (.fork (leaf 0xd619431823) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xee15c1b817)) (.fork (leaf 0x17627c4d81b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d638c5586b)) (.fork (leaf 0xf21d432855) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x120810)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1d61ac2582b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1d22c454889) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2744680d) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe3dc024e)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21642b819) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646a859)) (.fork (leaf 0xda1ac3284d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1762b4558a3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1de33c6588f)) (.fork (leaf 0xd619c31823) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1422741081d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ea1d432855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcbd9031e)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19a32c6284d)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x6a054)) (.fork (leaf 0x1aa2d44e895) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c638a7)) (.fork (leaf 0x10a16f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xbcd722e2)) (leaf 0x17e2bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba35462855)) (.fork (leaf 0x1ce19c31827) (leaf 0x10c611266))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c22844e899) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4688b1)) (.fork (leaf 0x14622c41803) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12589a)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d234464889)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x12e25449883) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x11a804)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a233464851)) (.fork (leaf 0xea1b432825) (leaf 0x106605262))) (.fork (.fork (leaf 0x10b13f) (leaf 0xea1cc1a833)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021e434859) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xba15422815) (leaf 0x123816)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x19a3144684d)) (.fork (leaf 0x1021842f85d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x19222424809)) (.fork (leaf 0x1b22844c889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23a473869)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be35c69857)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x11161b268))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1ba3544e895)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f63cc71873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x145683286))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe05b924c)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19231c62889)) (.fork (leaf 0xba16c2981b) (leaf 0x129822))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23dc798e7)) (.fork (leaf 0x12223c46889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1b42682d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc738e3)) (leaf 0x1d62ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c668c9)) (.fork (leaf 0xd219431825) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xee19c1b827)) (.fork (leaf 0x1be2844f88f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xee1cc33837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x122814)) (leaf 0x1722d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1ba3446684d)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10d197) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xee1cc31833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc0d7a2f2)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21a433865) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023f44087d)) (.fork (leaf 0x15629c51883) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f63d479873)) (.fork (leaf 0x19224444809) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xdd5b324a)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1742d855) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x5)) (.fork (leaf 0x16a2644a893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xb7d68236)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9611421803) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4e891) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3ac678af)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x124818)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe61ac32863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17627c4d893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ea1d439865) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc7d8830e)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ac3184b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1622a452889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x147e88288))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe35bf24e)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 14 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646a859)) (.fork (leaf 0xe21b43282d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1b235c6a8d3)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1c61cc35863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4b88f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21dc2b837) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xcdd94242)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ba344668c5)) (.fork (leaf 0xc217c2d81f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x610a212422843084)) (.fork (leaf 0x13e2644b893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021c437831) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11d88a)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a433865) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca15424845) (leaf 0xda1ac32863)) (.fork (leaf 0x14227448821) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x18628c41803) (leaf 0x14167b284))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xdc5b124a)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d633c668cb)) (.fork (leaf 0xc21742d855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16626c49883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1de1bc3582f) (leaf 0x139842))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb5d64234)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x20230440841)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac738af)) (.fork (leaf 0x104a07) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd55a3246)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xd619c32863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xde13c1780f)) (.fork (leaf 0x17627c4e89b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63b47586b)) (.fork (leaf 0xfa1d439865) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc658523e)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61b43582b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e638c698b3)) (.fork (leaf 0x13a2344580d) (leaf 0x146685286))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12781e)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a232462889)) (.fork (leaf 0xb614c2581b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16224446889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3746689d)) (.fork (leaf 0xe21bc3382f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb1d5c2b6)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1a233c66851)) (.fork (leaf 0xea1b434865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1622b41882d)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd1d9c244)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da374668c5)) (.fork (leaf 0xfe17c2b84f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x18620c21803)) (.fork (leaf 0x1b22644b889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc2d7e23c)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235c63857)) (.fork (leaf 0xf21a432849) (leaf 0x110619268))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da3345688d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f63dc798b3)) (.fork (leaf 0x11e23445883) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xdf5b724c)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1742d81d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x5602c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xb9d6c236)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e635c69893)) (.fork (leaf 0xde19c31847) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822844f899) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de39c6786f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd8daa248)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1de3446788f)) (.fork (leaf 0xe619431843) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63ac6586b)) (.fork (leaf 0xfa1d432855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc9d8c240)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b235c64859)) (.fork (leaf 0xe21b435865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1762bc568ab) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2b44680d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe45c124e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce324638c3)) (.fork (leaf 0x1b21642b849) (leaf 0x1288a0))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19e27c4888f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1b435865) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de39c678c7)) (.fork (leaf 0x15e2b45582b) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c6584f)) (.fork (leaf 0xd619c31843) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xea1942a835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xcb58f240)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x6704e)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x108a0f) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbc5712e0)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1aa34c62895)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1338b6))) (.fork (.fork (leaf 0xca12422843) (leaf 0xbe16c2b853)) (.fork (leaf 0x1822844e899) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023c4748b1)) (.fork (leaf 0x12622c41803) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12581a)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b234464889)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x340580a012223846010) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c237c6789f)) (.fork (leaf 0xde1ac3382f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xb355f2bc)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1b432845) (leaf 0x105e04406))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1021e43a859) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xd2d9e33a)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da3346284d)) (.fork (leaf 0x10aa13) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x15222414809)) (.fork (leaf 0x1722844c889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc3d802fe)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1be35c698c7)) (.fork (leaf 0x1d21a432829) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17a2d44e895)) (.fork (leaf 0x16a2b4548a5) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15626c45883) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdfdb836e)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce33c63847)) (.fork (leaf 0xbe1742d81b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3545a875)) (.fork (leaf 0x19e27c4780f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23746689d)) (.fork (leaf 0xda1942682d) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1de3ac738e3)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xd219431845) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xde19c17827)) (.fork (leaf 0x17e2844f88f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23b4758ad)) (.fork (leaf 0xee1cc33857) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcf597242)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1da374688cd)) (.fork (leaf 0xfe17c2d857) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc05792f0)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xd219c32829) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023e440879)) (.fork (leaf 0x1c629451883) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f63d4798b3)) (.fork (leaf 0x15224444809) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xdcdb2362)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d6334658c3)) (.fork (leaf 0xba16c2a84d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13a2644a893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1d639c718c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11b806)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ae35469853)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10960b414))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4e899) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021f42e83d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd65a5348)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xce19431823) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xea1541a815)) (.fork (leaf 0x1762744d88b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f63bc758ab)) (.fork (leaf 0xea1cc32835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc758730c)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61bc3582b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d22a453889) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e634c59873)) (.fork (leaf 0x19a2744888d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe2dbe37a)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1b21642a849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e23c4580f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646a899)) (.fork (leaf 0xda1ac2682d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de3ac678cb)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe61ac31823) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xda19416825)) (.fork (leaf 0x14227c4d897) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf21dc39837) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xcd593242)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x19a32c4684d)) (.fork (leaf 0xc217c2d84f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2102202402803004)) (.fork (leaf 0x10e195) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ce31c53867)) (.fork (leaf 0x1021c437869) (leaf 0x13b846))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x11d80a)) (leaf 0x1de2fc578ab)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd219c32863)) (.fork (leaf 0x1c22844e891) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x18624c41803) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xdbdb035e)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19e334658c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16625c49883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xb5563234)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233448851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1722d41c835)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x102a03) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xd4da2246)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xda1341680d)) (.fork (leaf 0x13e2744d88b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3b47586b)) (.fork (leaf 0xf21d439835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11f88e)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be35c63857)) (.fork (leaf 0x1d61bc3686b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63cc59873)) (.fork (leaf 0x19a2744688b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe0dba372)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d232463889)) (.fork (leaf 0xbe16c2581b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a224447889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3746a89d)) (.fork (leaf 0xe21bc3582f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb155b2b4)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1a233c66891)) (.fork (leaf 0xca18c22825) (leaf 0x131832))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1be27c4d897) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3ac6686d)) (.fork (leaf 0xee19c2b837) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd159b244)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a23344684d)) (.fork (leaf 0xbe16c2781f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x14620c11803)) (.fork (leaf 0x1722644b889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11e88c)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be3646b857)) (.fork (leaf 0x1d21c434865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1922a444809) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xdedb624c)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1d633c6588b)) (.fork (leaf 0xba16c2681d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x87)) (.fork (leaf 0x1aa2744a893) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e639c718a3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x13a844))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb956b236)) (leaf 0x1de2c4578ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xde1ac2784b)) (.fork (leaf 0x14227c4e821) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de39c678af)) (.fork (leaf 0x1021fc3783f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd85a9248)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233c6384f)) (.fork (leaf 0x1c61ac32863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1422744d895) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f63ac658ab)) (.fork (leaf 0xf21d432835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xae15429813) (leaf 0x120890)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1c23646b899)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2744680d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe3dc037e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1b21e42c857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xda1ac3282d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1a233c668cb)) (leaf 0x1d62b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe619c31843) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x14227c1081f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ea1d432835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe615429813) (leaf 0x121812)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da374668cb)) (.fork (leaf 0x10815d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x72064)) (.fork (leaf 0x1aa2744a815) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ce38c638a7)) (.fork (leaf 0x10c16f) (leaf 0x126645274))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xbd5732e4)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea35462895)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1b235c2c857)) (.fork (leaf 0x1422744c821) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x18622c41803) (leaf 0x142854))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d236464889)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16625449883) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb4561234)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c234466891)) (.fork (leaf 0xda19422825) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23bc678af)) (.fork (leaf 0x1021e434839) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x123896)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1da3746684d)) (.fork (leaf 0x1021842e859) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239c64869)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc4d82302)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ae34c63897)) (.fork (leaf 0x102169) (leaf 0x11161b434))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63cc698b3)) (.fork (leaf 0x15a2444688b) (leaf 0x145683504))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe05b9370)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a232463889)) (.fork (leaf 0xba16c2581b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14224447889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba3546689d)) (.fork (leaf 0x1da1b42682d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63cc758e3)) (leaf 0x1d62bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c2344678cd)) (.fork (leaf 0xda19431845) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x620bc1682b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xee1cc2b837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x122894)) (leaf 0x17a2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da3446688d)) (.fork (leaf 0x1be17c2d857) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11620c05803)) (.fork (leaf 0x13225c4a889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61dc39863) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc157b2f4)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21a432849) (leaf 0x134838))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023fc4087f)) (.fork (leaf 0x16629c51883) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15226444809) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xdd5b3364)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 47 [45, 43, 111] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d63346584b)) (.fork (leaf 0xba16c2a81d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x85)) (.fork (leaf 0x1aa2644a893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d639c71863)) (.fork (leaf 0x1de1bc2782f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb8569236)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635469893)) (.fork (leaf 0xde1a433863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc611421803) (leaf 0xba16c2684b)) (.fork (leaf 0x1822844f89d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x124898)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xd619431843) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x13e25c0f817)) (.fork (leaf 0x17627c4d88b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d638c6586b)) (.fork (leaf 0xea1cc2a835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc8589310)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61ac3182b) (leaf 0x114621440))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1d22a452889) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148689288))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe35bf37c)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x104159) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1b43284d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1a432863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xea1941a825)) (.fork (leaf 0x17e2844f897) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfe1dc39857) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xce595242)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1da344668c5)) (.fork (leaf 0xc217c2b84f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae27c4c897) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021c436831) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbf57723a)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21a433865) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca15426845) (leaf 0xea1cc32863)) (.fork (leaf 0x14e29451883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1f63d4798e3)) (.fork (leaf 0x10ea1b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xdc5b1360)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19e3346588b)) (.fork (leaf 0xc21742d84d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1a62cc49883) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb6565234)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xda19426845)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1021f43a85d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd5da4246)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe619c32863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x7a0d40e815)) (.fork (leaf 0x13e2744d81b) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfa1d439855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc6d8623e)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61bc35863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de39c578a7)) (.fork (leaf 0x15229c52889) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e638c69873)) (.fork (leaf 0x19a2b44688b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe25bd24e)) (leaf 0x2023045f8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b232462889)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xeadce252))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16228448889) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ba3344e85d)) (.fork (leaf 0xe21bc2782f) (leaf 0x138840))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb255d2b8)) (leaf 0x1da2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1a233c48851)) (.fork (leaf 0xda1a432845) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1be2fc4f897) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x106a0b) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd1d9c336)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba3346284d)) (.fork (leaf 0xbe15c2781f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12222408809)) (.fork (leaf 0x1422644a889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23a473869)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc357f23c)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d21e434865) (leaf 0x110619430))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63dc79873)) (.fork (leaf 0x13623445883) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xdf5b736c)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a2334658c5)) (.fork (leaf 0x1ba1742d81d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x5702e)) (.fork (leaf 0x16a2744c895) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10116f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xde14427847) (leaf 0xba56d236)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635c69853)) (.fork (leaf 0xde19c31827) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb215c2a853)) (.fork (leaf 0x1822844f891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de39c5786f)) (.fork (leaf 0x20220438861) (leaf 0x13e675282))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd95ab248)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19e32c6388f)) (.fork (leaf 0xe619431823) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63ac5586b)) (.fork (leaf 0xfa1d432835) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xca58d240)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646b899)) (.fork (leaf 0xe21b43584d) (leaf 0x115623444))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ba354668c5)) (.fork (leaf 0x15e2b45588b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13e2444788b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe45c1380)) (leaf 0x19a32462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24e449d82f08adf226c44a82f48adb2874524456b88de159a2a9c8f10aa5155e1ca839705dd155615c88d10aa723d417a454f8dd624ec36d454d947e1d6c57787548a97165c2ad4549915a22c4178453387260e44177452d911a290a15cca45119a0ae4468452b87020df41774387861a0f721c2c387070a0bba28acef51e090f561ea8d3889ff0f5469b44e987aa34d226ec3d51a65133e1ea8d30868f0d1c62644c7868e312a262c3471891130e1a38c46896b0d1c622436d86da30fa256c36d1879129e1b68c3a894b0db461c44a186da30da1ddc3bb1841125e1dd8c1e891b0eec60e44818776306a23dc3bb183111a60058c1088cf0f1c5df4465878e2ef222ec3c71775115e1e38bb8889b069c5ce43bf877e2e32203c3bf17150f0e1e18b7e87930f0c5be436796de0f241b38b6088030f245ae4099946a0262033ca3900cd0fee50e83e1902225321efc8b908aa107a1eec43308410f6e1c682ee87b31ba43ac408181020bba1ebcd4b1a9a0bae40982eb14850f5669680011a5d0f4e0cd8a3e87a324f449f82f0878b26ac4ab43bd972a2e5c04bc647012e2912058c0b114810eee60a82fb182d0db66198c3502631bb451f813114810d7e6118a8d18490d3e6278c5102b90d1e62082ff188506ce6018c01150a2f6207cc0f917d9002e0058bfd17da0cf400583af078e2ff40d98baf177e2f4400583c7034e2ff40d98bff17ca2f9c5ec8bcd177a0f445d6433d97862a0c5e241b397da2e9453b8ba680170f4c0d983c717820ebc5d983c517460efc5c9834f068e0d7c1b683bb067a002c7818f011645002e0058b30867b0cf459f43bb87762d221b6c36d16ad0d7e1af8b66868f0d1c5bb434f877a2e120d9c3c7075e069c1df83c317aa2f5c5e28bbf175e2ec45d38b9f171a2dfc1ea8367069e2d7c5b08b5b169e06cc5a643d596de1a645b543d3878e0ebc0d38be917d62f641e58bd1177e2ec41e8cb9d172a29c45cb43cb97b22f0c53e8bc487930f245a582f716990f261a78b4e878f2ed417e8bb6875f069c1e28ba0834f0f1c1e483af06ce0d3c5b88b7316d62d7c5b08b5b169e069c5a643c987862e021e3c3bf171d0f161e283c3077a2e0a1e2c3bf17210f0e5bc800316f50efe5c382f917110ef61a383af16e90d1e1af834716c90d7e1b6835f16a90db61dd836d168d0eee1dd83bd1e023bfc59043bd80162cba1ddc33d16790ebe1a3836716c50d1e1af834716a50d7e1b6835f16890db61b683af1dfe3bf458f43af80162cb21b6c33d16750d9e1a3834f16a10d1e1af834716850d7e1af83671dfa3bec58e436780162caa1afc33d16710d3e1a38b41069e0d7c77c8ef716310d7e0058b26869f0cf459a4347868e0d3c77d8ef916350d3e0058b28868f2cdc19eca391665002e51a8b248013002456b800a8647002456a800a86130024569800a86070024568800a86030024564800a800f0024556800a800b0014532800685ff0014531800685fb001453080068007001452f80068003000452e800285f7000452d800285f3000452c800285ef000452b800285eb28ec51b8a5085e728e451a8a4e85e328dc51d8a4c85df28d451c8a4a85db270c00542e79382002a16dc92d00150b5e41380068583209400342bd9046001a15dc821000d0ae640f8006856f207400342b59036001a159c819000d0ac640b8006855f205400342ad8fe6000a155c7f100050aa63f7800a85431be4003429d8de6001a14dc6f1000d0a5e36c8002851b1b5c00142878d9e000a140c665000d095e3318006849b197c00342458cba001a121c65b000d08fe32c80068467195c00342218c5e000a10fc62d00050876315800283f718a400141f98c4e000a0fac621000d06fe30f8006837b187400341bb8c32001a0dcc617000d06de30a8006836b178400141b38bbe000a0d3c5dd0005068600385db0009067600385d90009065e00385d70009062600385d50009061e00385d3000905de00385d1000905d600185cd0001052600185cb0001051e00185c90001051600185c70001050e00185c50001050600185c3000104fe00485c1001504f600485bf001504ee2dd8008827316e400441378b6e002209ac5af001104ce2d280088257168c00441258b420022085c54d001104262a58008820f1524004410588ce0022081c4650011040617f800481ff0bf400240fd85f6001207dc2f9000903de17b800481df0bcc00240ed85e20012075c2ef0009036e15e8000819b0aec00040c585720002061c2b70001030615a8000817f0acc00040bd8562002205dc2ad001102e61558008816f051c00240b5828a0012059c143000902a609d8004814b04e40024091826e0012040c109000101fe083800080fb0414000407b8206000203cc0c5000901de061800480eb03040024073817e0012038c0bd000901be05d800480db02e4002406b816e001202ec0810001016603f8000809701f4000403b80f2001201cc075000900d60398004806301bc002402f80da0012016c06b000900ae0188000805300bc000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x7743cc481b9486268c4c682e70a5920661078a8f0425205e75189af1d49205608d80b704210d966cf83651b411e6617c83810f31204e17e8643121e199a402cdf111ee37ca3ffc773038a0bd400282f28fe7344c14a8d108fe3339c6618cca8fdf367c44e8da08fdb241452a47e9883e29ec21441a3834628fa3f3ca09140a29523edc37508491f662128ab7083d1f4e4da84d313051f3652382cf0b0612aa386c8f311de2952383c42d089610a2345c15b04e2099233dc52902a213ea2b2c7070e1a0bc214ac295148111a613b825e83e707cc0f882ee88cb1594524444d82b6097a205ca3f135a168a1e5c11f0dad0f1e01e817a8777102c47b8a44875f183c308835986b2290a1b6c71b0e3a0bc21afc2f70bc90d1e38b871105e1069e1fa83f114a503e66cf83731b41002e1af87cd068e0db41df8c3107761194226800b034e0ebc1e38c111802304c5e183cb01f22f14601867b172d03e65ce8bb101f22f14601868b174d03e65df8bad177a2f4c5f280f917f111362268bcd08d206cc5f0446588d206cc2328be517f6002c60947cd869e316a1afcc6f18da1f341af8c5e8f9b0efc61684ad098e125e1a78c58877f125c3e6845d17f60efc2328be68f9b303c22e8bf517da30346018a87180111761df8be317c20f2c1e1c36717910efe1b3844d179d0d9e22e87cd0fa60efc1e187bf06cd1f4e1de8b9a8f9b1e7c5d547bf8f7e2da43098b6a8f7f290c3df8b6b0c222da23dfca3f16d601945b440079a3e001c69047b79ab200146ad47a79ace1e9c6b383191ad11e9e52188311ad11e9671584611c59179e74c899b1d3515d652385e71d8a15d476145e78bce29223d1cee506463b9a233ceed00123bba232c44d17a6119c3cf83af175d113623287a3077a11323d1c79f1759089e1138a408f3f2e940588ba68f3b36646d68daf1b3e36846c98abd1b1101362fd8a3500991e6604680828f2f0bf4179479585ba0c4c15f47878dd21d5a3c1c00106160b1c15f47819cfa136c73f477f948a190c48787328efb19ac2f485e48ef722dc31d86308d1f1a3c3414779826202c411347778e061d6e334866b05e11d465218a3f136a168c3a8880d0e851d4626988868e87168c178473f8c820be445b864d0c311cd615982af0e6507d651f8755053607d417a4733948a1cc458788d28503091414086a68e5f1cbc3d185c28e63232c522429b947e18b414d87548e5f1e943d3856e824f29042cd81270153290405486ef814e0bca093ca41024e1bba396cdf11be61a244868a448e5729244fa8b0f13f90f6e1c483da846308c45204723930a2bdc4c645758aea291a2b0c56114911c7e5248a1d126227d2076c3e301da0fa2381c6a9047e1bfe35a82f48df7074c0ea82ee8df329cc10846f7846e045c10946f583aa020a269c83910760bc2268ca470a0e11dc255448b89a2134c17940d581a2035417744898916122417745098a02142452946a5914a22ac17a423f8d5208fc35246f3919a2912378c57108ea159a377c237045d02a6113822d01521bb611c82f28dc3154c1f286dd9212243c17a46d99212241448782f50ede295236bc20d14de0842316c751147d178e393817f153205e20cdc5970bc503ae51f8a430c5a14a42ff8353033603ac36ac0a505e51b4e765859d1d99179e7618ec50bce283452246d1920223f417a46498fc61922367c58307611b3649a893305e10d5e1ab8a428d8f322c65046c199ae08f466c46bf8d6e1ae431746ab91aa2912351c811137616ea350c57b04211a6e26f8a528d331bac4a646639142198a349cead06063aba133c7c90fb6099c348caa704bd173614785cc8d1337c41fc8df28ccb39f473f896712d20bd2331c6b9125d198617a87fd11a9197e1bc85608cbb27e457e89fe8cb7108c560841e8cb31c044c446579b86376232ac701136a20b42fe46539c720c0471d46339d9e18ca2afc55f0ae6291a325c38b083d0ab640682ad12a519263e4866d145e1c2c2ec87c08c8f0dd4522462d948614a41ab46298c5218b44a945dd8bba3b62319c5dd1dad182e3058a4488c324ac2308a428b5f1bec37585ae8c5f286450a8a548acb1594552855a8c4f189c355462d85760b04435462b84c22a8c12e4629855e0ac4435462795be1ab2168c2d1148d18965158a190fce28ca310c94f162a254a30fc70b145e262a30ec4511485186e495860f0ba9186633486308c2f15dc30ac1d70ac1182e1da8ab1076d17fe51f8529033d17f64c48b17130d17e63b0876514a917d66e88d7d1b7e364c6d444d59cfa135473f45e79d86161476245e383ae159a2f0c86d160e21aa2efc8ff14a9177676983091da9176e4238853111517663c9879105e1172645e85c88baf28a451945d58d4a2ba435345d38f9219b433f45d1958610822e7c93107f517360f5825c8b971c044c745c991760bc20d2c1a5147d171e0ef825e8b8b1d4457887528b87225c44c8a548b8319fc574867c84cf1f6c13345bf895e2ac425845bb948622245838886884f0dd421345558aaa29122dcc9990e0226d42dbc82d130d16ce521835b156a0d5a1adc35b1485047e08f8a468b631fec43645af85f61e3437086da8b5329243c685a7941627da2d2c27303be098a2d1ca3f0dd61d42133c1d104cd16861fb83f305e5067e0cf8a3e8b1f222c581888e8b03) (ReplayFast.packedGroup 6 0x378245fcda51b7522e60038d8e8fff35e46c747a79af23652267c4cf0f4d1fce66e8cf08f6f337467b47a38a86331a349ccb1198d198e6588ccc896b12d4650434f869e31f230ccc6318f9179e1a78c76894b318c63b440787ae1fcc6d343d7800e1edc6c8400787ae101c25280071a850f5e1eb8d7a880f16b420388cf1a1116b62d588cd19e516ae2cf88cb19bd167e2a188c71991150e2a188bf1965150e25a88b9194512d625084b5191912861a784a118f10d3e23d834f18c9034648983010cc5020e17c80d1011607a404144638eda07043ff42a7917a18e417c878f0ca21862152c2a70549104623184108143118c050406988c601a202ac46300a915062a1854080a7150c029409d8b3e0272207c5ad081d07362d681cc89cf16ac27341cb8b56072a1b3c36711c10f261b38bf107921e8c604447b86ce11ec3498bf28aeb179c2ba48d58bce2352468c8d111a925d673d8e8a92e339e4745496f9cf63a224b5ce791d11256672a8e68929f395473349479c2e13fa4a2cdef1c09250e6f68e04925f37bc701492d9bda380a495cdc31bb5249e6e28dda921737146ec49079b3636c2481cd9d1b6124066ce8db291ff13146c243d599fa0f5247eccff07a923de6698ce891e3335467548e9995232f2473ccab197d002e0058c9891c7002c64b48e197e211ea1b3c8e106ce2f2a470cbc717bd119e76e8466898f3b6c23344ad9dba3b8224bcedb1dc1033e0678c808803033c63f400b819e002c64143bf8802319a067c8e1092e131c25680cf077e30ba470c40118d5236e2008c6888cf3b7c23345dd9da217722bacec10ae9235675f857490473af441148d39d76208a2f3ce970bcd234674a85e68f7f3a4c3df47a59d221efa3cfce8f0f3d13fe71484fe89d3389c27446539c4a194c3d28e328ca7194c72047f39b1a1ede1eb8d76898b352426244c39a8e130a253cd45094d1e9e6a084a487af001c3d387b71a7e0f5c6a747b78f6e35723d3c7a71ad50f5668783d48903343424044579a16115a267cd07080d001e46784cf000e34143f98d14800f001c69148cf99de233666d88cb998a231e65788bf993e22e664484b598ea12861a78c6088f7301c1e4434f8f460d3c25a84a1184e301423d434f869e314a3d1cbef0d272f1c5ed43bd96b60ef228acb590779119e28a84670f463baa233c4671de5145628a86930f463ba2349c4671de1179e3498eab0bce3a82349c6931d691efe3df8ea90bce3a7a3dfc6931d651e7e3cf8ea70bce3a723cfc6931d6113fe27f87a51c6d13fe3298e4489d313a43d28e3489d3194c72144dd89ba1e9471844dd8ca638fa262c4c509ba0f5c6ab44dd8f6e3592262c7a71ae5130e26184c507ae3552262c7b71ac5130e3d38d70894f129c26183d71aa5130e3db8d60894f1e9c6b744a5894a129c1eb8d50894f1edc6af44a58f4e35b21eac3d5094a1fcc68e44a5800e34aa240c4ff09021fcc68d4481800e34a222bc4e908ae1fcc68c4457800e349a203c4dd080e1fcc68b4407800e3492200c401098a033c61584a688030d3c62b43c98792130c252848118510f261a78c54877b115c3cf83bd080e0f2420087be8efb159426982f10c121df236cc90d0db1043617d816302520432459c271023a08423f6cdf11be61cb43f6463782b611a2318c2f90c6e18c23c3ca3f0ebe1e1a458c2f90112020a454c4330fb51e560008794914f0bec239811302191dee17c877a91470be4334877a8df308dc08b86f90ded228617b877c8deb0be405680828baf0be437a40098012175a351c6a314852246230864a911f0be430c45db8bb6290a312c0090c490f1617182dd05ca0f1452142a3852a0a8a2a7c2fb0a9d223660186bb1801222e3408ae50d0d221e12f8a9b04c516fe2df8a468b5f24ec2d740c785fa031a3aac755147d158e2b18a488ab7156c52447578eae28fa3acc759147d0ec61d88a448feb00043fa43038606271a2dac88714850c8e19185b48ccf0bf4333488991a62912442c8cf14890afe00082be9107234452246238006188a440c301125d163e2c78a4290ff2244521487d9112290a43cc88b148512ae2558a4690ef0bec08643b3876629121dac3b514890ee61dc8a4488d70c0423543b7876e2912433c2f9010500ce17b8032896712cc52344a98952291a257c4af148d12c62588a468aa30c0c2a846db85f61b6a115c22b148108b61168a40845308a4520422f845e29021aac3551485217e1918a3086bb0d74521435386a6290a42dc9f9149121564fe8a48904327d452445bd93fe29222aec9fb149112364fb8a4888bb157452443c385f218c219ec0090b79033e24680cf1816300435d8c02819f208422e8bed067a11745f68821019e0f0c5ef8bc708ae1e7c1de840707921efc2008b5914d22d6a19ecbd917ba0cf41e140cf9786033c5e2484d83a21b461488268863737c43688df281bf0c4c18d82ee81bb037c06e82ee90931f1c32286828133025c04c4767990a1d9c643484788f20bba41ec0090b79179617b882f0c1a179241bca3f0ebe0f622a6ca3f0a9a0a6c3b182f49053240c4858a54904f26b4412c98b1612260a3dfc7bf16d9117622e8bf48aeb15d476448238aea3b1a410c45d17ed0ef61de8b988f3f1e7c5d4477583621dd451f481f948202bc14f82268ea71d4c51f481d81ca))) (q (q (ReplayFast.packedGroup 6 0x2912592ce1d123e386a591cee308cd28de51b8a44831f059413b818f15112c860ad8b1f8a4213ea58ec76718bd2c6e01e8507163304740bd4b0d81b2298a02bca450c86243c398403780ae00dc019411983520462081c10502060fa2585ca430a5a0a6c2b747f78fee2c1e40187f494f729ec4aa4b03886e10aa0c7cb03007a063c0be405f80be2c0e01e803295c71ad42f98a390d032b8c3404b018d6e1ae452a4af7948a200432286f295cb2b943554af3812e19143054af1857a0adc4424aed85ea180c3814aeb948628fc4da860f068e07d253fc451148611842b78a7f13e92b5e43988750bf6266c0bd4ad588a2290c4da8a7695a726642e54ad1933621ba4b9c7d10fae170a1e8c93105e21b9c4a6897307a12b3616482de958f290c4da860f0b692b0643782b710d91b9617883470dca0f4216fc2df057d17162e28a3e94fb1ba43a94a7b856a253253ac23314e929c618a8a6788a21fa2530c0b505e5293e6df89cf9bae37a453049cb94fa21d24e0c36b05e516562ca856684af0a3c53341e784e6079a121c24304ae1a9a3afc75f05e926c63b087548e5f02c411346bd9cee25d452d85859d0a3a1c26a8e6b1ce113e6187830b15210b9e3fc87f483cf03640f3842508c2273c53d8a59148e221c51f8a2b0842290c4da8a410c1e07d443c85b504be05541318291110e28fc3078233050228ac27c89b50bfa0b9c316802b132a214c4278897149e22244e585851362093450587e70e5e1af433380b101060bbc06089c0949f1aac4a48a810b2e26da126c095155908ce12682330d4d273e0e88a408afb39c4740450f8a1e0f262be832286cf37446f28dfa83670d9c0d983c892f30c3c1858a8c8c6f35f46c9452f92fe25e424641b1990a06c464344099be210246f944439486226c52741e781b2290422181e708a2107c06c827304be05542eb8a9289b3166c17483e3158e0fba1e8c3d114e1135e51f86e912aa0a843ac41e781b2079c0f48ac08887290421b8a4514f6036452184d7148e09cc0e88587110e097c1318a3f052228ac4da89cb0bae066c498872b1452136406c8437148a09cc4438a43147e183c5018a070886118453b81f50b860a0435e86a7046618dc444884f139d136620f84f90056273c4cd8155023a2b3226bca43148210f42188a7b01b2135c0e88a4089af09bc139888704be098c51f8293145626d4307862d0eaa04c426b8a43147e26d423085b51292291c54085971555135e20f84f9005619542fe81551336291c2eb811d05de030425784ab024a15cc5298a81038e136426b859d02f227e42974acd85de03042554acb9cbe39c2564ca4713362a8a560c4511526107a55bc497098d2ad66428773190d2abe17583ec939f273c4c349cb9392272c4c18636955b04741054aab8ae6159a554c93d15291b766f886dd1be52a9642786f2848b091411988829547047425849b19362002254dc99913092a5e6ea8de8952b1fec3fa4a93862e0c441774a9183ce07a41774a8d83b607741774a8b948621e4580852c951309dc0a682608cab266432a4a87990a1db46434a859a760b4469e4a839a76200469e49cf939e2622540c55d162e216a53fca4308c2180c2c74a61928a23844a38e13129e13a45304a7b949229ec22e8573148d29f656e887294f7077c5244a7794861184307887894eb0a04441463d8c7a0bc2297c04105e50a6614c852f067929c617886df0db529be6f48dfe94d337fc7094a6782ce0972170c2e1057d29960848a5294c710dc2104a4f949e290a530c96b1ca6296c52fce6314bb39d474243bb87760bca52dc8d10f4a177446984970c66131a0f9c317062207ca52cc4251572108252bccb51995293e5278b0114a3290c30289b50a59293e5218605136a21e2526c63d07851a8e30786a29497036421b8424947b097454c826294771abc57386a88cc329142aa85530c86198251cc5f30d6a1a1251bc55305ea1ff44444a358a0e19ea519c651078528c628c84fa945b245c2fb86450faa19fa515c71908d109be137828904c51c263e487088b0f161c5234a2382622532510c6b30c7e1a0a06bc55b0b2e2902069c0d301ae0bba116c22b152208b250fc2f1141a0d7a0f7c1ef03da26724d1c9a31322263250dc7c50e131bf43e0417d82fa2a2c0c143f3948a0b341f983b88bdf1e4c38485ef0bb1285e0b6816f07b5284e52485970c2d1a3e31d868f111d28462f5835e941f290411b8123045d2836389870f05e127fe0ab82ee93fb0a3c13441f58b6a21e415881f48e131c2438282f085cb0afc3ca82e50b6917be2f7835e93f711cc23882ee8baf0e3406985d693f3290411c80a7045527de32086b30d0527d617a856f100e21fa4d7c0d9135d278e2cb859d1041276613980d903a209a2118c64d0c6108be520822f14f208c2423c477108d275e523811d0a260b3c3e68acb09510b1616282be829f00f406b814f0065274617182be823304640c046178c2e29220f1ca490ae6078c22e49c785920afa4e2c12910ed270e0d481ad05e527065228587137f02541d849bd88fe26de2b88566935f0a3c13b814d04d1175e05680890bad16162c28a46934f19d41e1444388862464522499d863a0c7c17748e19bfe38043448de51b8e3742467ce5b1cd913767268e2109b923366fb8e0a919737346f348c79b9a) (ReplayFast.packedGroup 6 0x27d452140eb8bfe03aa49ec175127a293a554c9ad12622b4a06fc0df05de211c5cf4a958cda2db24dfc27301b2059c4fe470386220df4566407d948a160c4df407b80fa01ea064c1870e05017e064805e905720ac54a4a7790662aa2515c45114ed1e2e38a8a2a81af1e24524878b01ad2e4623882e3138d2d8641a8b6095ff138c5c84af188ee0ddc164879495cb2bfc522450f83d203941c686f4856f0adc52282bd15ca2bc2220c4410a1d2f7e238838905c61e0a0aec1e102ba1ee412e4619899e18625eeca1d0b792f6e070842497af282c2ae4bd58f121232135c5190a4a09aa5e9c0e708412f462f98872979f039c5484bcd9c2613a22d4ca49127e16a25e5c60f0c592f2649b893108b92f1e51f89ad053509d6030803284d709d41358a52978b2ecc0738a589787039c1774bc188b210a25dfc8af14912ef64988a4896c3181c5b04bbb8c0e28425b2c60716c92ee653d82f495032a045244bb7852a28f22cac1eb0b292ed623e847f05dd2ece4db89bd08fa0bba3cfc0e510cd18463cf894e841f0dbc1b88a5280db128425a86c7036231c2032c0650c2228fa035c06b00da083a5bacdfb0a2b2dd47078514845b08b45204abd80ea01e4107407780e201dc10747638d062b64342475f8ec61d7a534ca6909d10dc66cf83711b410dbe6d08d9f06de23363f78a42913b367c55e8da086e322741b88a4289bb233426e4ac594a6147c0d7819e8ac7292422e8ac50ac52ec63078878975f20b44cd898c94d7060c535818087c326ac1f04bad82aa05641774831935a0d1c4c14319863220c452143839b6e0e0c6da4bab81fa0bca5d4c20b00e608425d3cccb19c12e96072899c81c72f0c0718bc494bf2dcc52f4af78cae37044968dd50f3e37a457b479d8f3a2cf25d1c1ad03091bb611b86ec95eb28fc37489bb0ea62bd43ab4ba181b2221a4d9c9a513661c32559c3790b2e1bc21abca4306b22acc1ab4b9f85ba0ddc4e344838906274234dce7d1cfe1e0434d4b9189c20bcc4b38b90973b2dcc7314a23944621da05ec0bd14a52e6e1f48ab307cd1b560c08b6b0da92e6616682f2955f203c5574aef92ae2bbc4a845ff948628fc02d852906ae00ec2ff4631948a09143184b9787fe294a500c789141628025cac00308060bca5c9c90905e92e4600182f4971f203c3fa4b8d84fe082a5c5c999131d0fee4dd83fa80f701ec0868a4097130a0c0888b6a970f290c3f78da8936328fc3f089b089fb13f4518454b949207ac2a54b85922e247c522837508512c0e1ba80d908a22c0a5c1cc85190e07040e282f29703117c05783e28dff1acc37f4a1b82020bca309c7e314350196032861314852dfe337868296fb291c28287cc96f704745bcc03f164b05640bd41fd83fe07f42554a638a56298a57bcdff129e384c4b584e911a22dcc2ee8e63164639d43198e850f4a234a542c2ff05e92476489891d14a9296e5228a0b15ed293e1688b2b0fe9205e5228ae511091af652388170d79273e40b8b25150a36bc6e08da9149d251e40b8b25150a273a46dc81714b51e7e592894689bb2a1459284dc8ca7205c3cf4515964a194a267c51511b50ef654184ce800f145454183bd000e3652253ca83094d16ae28a83bd0b5633da261ca83098523fe54188fe8803145420043bf8a2a0efa1a7c3bd0a2a0d3a067c515019d0f5e28a8a83077a0f5a45cc3bd0a2a2a0c45c47a38a2a0ef43d1459f8a2a0ef42cf4407877a145454184071b75179e1de85150bcd16b628a83bd0b592dde1de85150b5633c225ac515077a12d2250c515077a128223dc515077a11ea0d9c515077a06ca2a1c515077a150c66648e9801623a2473c00b11cd234640b88d08aeb205c2ba48d5902e23523dfc8170f7d1e9640b87a492b32a144ac494f950a253a274cb2509d113fe5928e1909fd2dd65428e5096e72a1472946718ce219cc1784801923a217a168c80105a229125b8c12d10ed13b6276899b0bf92dbe17783db05c60f8a5b6c7c716a52dae0bd803503012da60b0816505dd2d9e276899b0bf92d96335871706bd2d8e52282f116a21fec3794b618cd61c5c5084b5f82da05bc1774b5d8e321f4a5aac78914820a3c13245ed8a2605ec02280490b8117a62f485ed0a0e2d525adc6c119c91c0e0c486010e052d66228841e96af09dc5aac15b02f52d4e3f187150f812a564068a9495ff221457f888296a322d445b82f0880b101407b82f28c1729141ba85a10c152d3e521860f137616d2202c3fd080a294a5a6c30b061e0bba3edc4370fb5221e13988868c2b29242cb8614969705542344b49948a10dc30546bb98061aec6004b47978619bc5e24367948a37243448366968b0a3c1324b438522032c1314b4190020eb404b86f2967f023c11c8212849b160c1264b3d9b16290c6d68daf16770d946c98b399aea35f2213c437084d2cde5428b251cae291c6c58a431afe364c6d78dc11baa37a46ff8e1309d2394c7318b331cbe39443298e0f1bf637946e88dbf166b36a46d583651aea1ffa599c8171cee16144ba88d50f4a2cc62ee88d30c662c8a597cb2b165b0db44c14b2b905620bc1784b298852296418880d2964f20b44c448e3861a10ec2e8c5d10845002e28a88e3001631c40d8400b8802002a542ce47126e392228acc23023e30921dec3bd0bf61452541ca83150a)) (q (ReplayFast.packedGroup 6 0x152c18c8a43043a087c1ba8451083e03843a586ae88f7266c4cc88b3023a09c40a68c7885772d1c23d40e38706381c4d68a7b051a330c30b8e8d15de0b5c6f9819d0312395c0f08c9b0cca39ac766878f0f12152c15d89e7104e20c455487190e921ce445a88bb18be2fd46388c871b9237741df8bd918f6323c2008ca5194e239c65d88f1199e315c5ad88ff19f23164527890b08ae33d415786c7094a253c071847a85771fdc5b08c1e855f32dc6658c3483b30abc15d8aee825f29040f0812f03b22a8c4d68a4714f60a345b08c7d13e61e3c60f854b0fe931f62b8865e954704bc57782d71546076230bcced0c2e1ee441348938c1e2494449415d8522057441387bd1479197e2cb865e984702bc6114c6d949e365a551ca45122e2a8a5e2ca4508522464551c6450e611d1e52385071545185e3de8cec8a9720cc41a82f083b329040ec812f15de291c16b80050a96165c0ec8c6e8a97185c522854b13e627ac5728a77104e07e41a346178b2e07641bc874713d6185a3a3c9ad0ae6209c38087190e2a22cc08e82710dda082c5b5808d175e14442868a43178a09942168293184104be52082eb1012201c15982b51006290c63681d918fe27cc4f5812f18fa205a097ca4103b2165c41389ad148e0d1c0978a7b0ae60be40fc821d0e8e0474138888504160de45c085d508c20fb41ce8bc498ff29040ec854b148d31f65598a4698f32dac3764c7785de31d605683e298df11d41c58aaa8ac32b3c2b04c6d948e290440182b303c2152c0f08c1f13e627ac3c7883518da20c22a5c5970a962b3c1c585608a970e2c2a54c6d9566205a23dc6bb08f5249e6e08d93124e273a635ca470b06141c08e8c41108e12c2634c71b0db52c164a98b0512a9319e2258c658862108a631c6850d061d8c024828302f52f0e2178bc2964b00f45924a85880624245424c6188ae338467a4abf87c62afc1f24c5d86ce145262dc29118ab074413243b1822612aa03ac3b100ea0ee25fdc76d0ea51206522864518a904b609688a688af2a0c22b43d5950623c466883d519ca23fc67c89070902195c527892d1b2e18446d6896b1b822fec46d43bd95060ef262cca83090123f654188fc98af2a0c1ea43d795060f5a45cca831171101e541840698ab291450586f2950b2a141794c538e2a1f8c3aa42d585aa0afa628c9b5068e263a627c93113562632626c8470a0a13ea052c2eb10fd0246052809103011d2e5128a2916011af626286bd1cae397a265c28f04b904be3a2874b12a9017609784ca80b3016402e83e29897019430383d280df0fb403783e298930f6c177899d13a110ae21983750855311e13889fc988b095c5204c43922e17dc33f4a5f9492282c457885a921735f46cc879d120237044858dd5125a37a43088dff12d62f3452f88da8f3b36643ce4c41823a09c4546808d04151f0633687c70f8102ae0f28393015622c2591cdd11bd62514308896b11a21774591863311a61e947428e75173a2f346ff88e1100a377261fc5730b260e2c0ef8566987b160c1054c3b933624dc2554c398c0e19ca61bca3f0c1e1f8c14d4c358d823382619c4bb1cd530c65418e6b0cc6338467a84571afa364c6d48dbf1ba237946fd8515098a39d44ba86930fe60ef43ff88bf118e13747308e711d0e1e942ba85dd156e18cc4118653185f3a0c72b88ce985b39f473f8969181927066cf8da101f2270251bc189033a28da1e5cc210795184e3c48612985708dc1084c29812e19fa613c54f05e13096141829504c9308e1488226984308ec11a8a52934b26444d2898e983f1e343c782f08afb397c2be4c1d852a098a60dcd9f0d4a368260cc53709d6262a60bc38f104130562c3857110a9304e117823701512b665398ad913ed1b26057845507c51b0e36186c90cc92a0e68182831a01033e54180cf182231ea067c0cf192530466428c8718e62a7c6384c0f9b6e0e3c6da4c0d9cfa2bfc73f45378a6e26ac52146738ce62842426c27101c2056c4264c0b94860b641f680fd06b5302616684a8890b074c2428b70980f025413f820b180b2a84104402d805e00b40c14c03885610f42188a52980319d433b82f097ff290c031845b06a506be0d781ab14a52af631d83c2818f0c64210407785e61bb4049806b80ee2af403580c697fb323c3b38bf697f737547428de91cea37fc5e68b9c97f30dd42288b7297ef317c30c8c8f192206c463884a497eb036413b869097e728fc14a860f0ea91a46348826097e3116c549865a96e70c145b94bef84e22a3412f4beb871e107a280c5011461045e08b81c103012fa651f83470c592f9e4168a4293fb07444fe4be58cda1f025f1cdfb1bfa20146ee88c691f726d42e545df91f6177a5f0ca3f135a17122b2c1450ac92f0e21c8a52973f09cc06c825e96e710cc21448e381b2238a539c6410d661a12450c21114e6084a2b2c56511410ede52283b714e60ee25b6ca490ae6158a478c8f11986333a4acc011002e0f6c16e845107c5253e5f68b470365122e1c48b58806b291c257818102f600d424544ff89fe2562253c4ff129d115e22b84a6880310046494a83819e32524accb7312b113165b98e648987130c54184c51b0d2b362618d82949f130c6c044e99c2a13a24fac0e517851dbe3448a450dba1dc43b787ec8a6f26b429b8a3e8bff) (ReplayFast.packedGroup 6 0x4ba146ca490ac2156a10fc4b3151e12ba0ccc131045d031e376881880c7018c52289ad14f60a340638b6116a1038e2cc833c818f018c15981d9102d018e1c1837501c6087c219843717b2247c0318199018e201c5218315083d031e1c1837501c6087c2198aef12ce10dc48f8bd900c62fac0cc841f09ea1ce42df40638576133c0678a4103c2326c65388e703b204bc75b8a491aea031c70383df1b420acc6f98ecd033a06243328e6b1d1a185c4d68a7b051a152c661865910e6317c5fb85eb1cae32941788cbb00c6200c3fa88bb116a23c466782af13ce37746e48c5716b633d447f8cf908ae31645668d7d12061e7457b421f83321092071cc8d01c507e62cb8c6e81c70664071415d8e7a1d0453d40e381c607640978a490f222bf4063815d0f72290c4138315170a152c10f40e3968e078464d81d919da036407380e101ca32345ec8bed129e35d409786bb099e292475b834f17fa32940cc81f902ba290c6c580e3062a2e1410f8a4701be0bec4ad40e393ce0e0c0638e0714823a344138b61052e1c041a385c918be200c6ee80e31986395c493421f83b20f7c5f5812f149203940738a4103c221cc43a8add0bd627fc60f8001100627d45778967148e211c4b0415d83b232340978a4901ce03940fc89e71d6e35d406383df148207844dd88070c1e29ec098828d148e2cac296815d108e2bc406f8b5f10ee044a0aec83116ba19545d780e3000227d408982710b062dac0ae419988a206643078a4283f3031c0ec89ad16c229ec146854b160d031e5a38e0707be36841598df31482078464d81d905f208840fc821d1b6e22141ba8c81195a1b0447480c70566076411081f9110a0dd452087931425031e6768cc311ee315c6468d75025e23fc75b85bd192637240638ddd101223b4577846112ce291c525858317b20aec26780cf194e32e46678ce519f2316452789030cae087c0708bed0d7624941a78a431b162ff42508d97194a3a346d6829f1b8233d46ea8457125e17d41bd421f884a107c48f831910e621d456e8ac90e7209c40668bad15ad031e15981d9044207e44428c7d056a031c4d68c8a818f0764110814707be04bc2de80c712b625b443a8adb10e1031e11081d9056607e4442837507be26b410f843701b2292c0638a2a843f3a3411081d9025e3adc52082b303f222146408c830f2633b436081e1193632b44748cc311ee315c6ba88ff033a062463e8e57056a36dc7038df31d9a19947358bd919122bbc5238583043e0b045248a4103c2076400289ad14f60a343a7874912b614b418a8c95044216f456a896d170a21d264acc9513ce11ec4c74c958fee2d841784c89857631c42678c7b019e2ff46538ca519720a7c6678cf519ca115c67c8c891215324e0ec82b3122e235a646cbf9148626ec4038c8b88660dd41ef8bf91486183c2968199063210a2644cc59149d31f652082b303b208840fc88851902320c3c98ced0d82078464d8cad11d2330c47b8c5706ea36dc70383df1b4237cc766819d031219947358aef100e290c6c5845118fa07640974c7d9d6e16f45fc8a4b1aea2f6447f82bb120e133c32b80cf125a329c65c8ccf19ca33e462c8a4f1b2e36b46e08dd51bd237fc5e684ff12d6291c2508e8d11b63a1473a8e57173912861ba845117f20c5463e897d0941320e1ba8a12990307643c7812f149131fe5ce8e74960f2c1c1784659933219625ffc715104d27fe00289fe97d7141c52349ff8e722faa493ccad1482078464d83bf019e329c65c88e90d820f7c6d08ecd033a06243328e6b11ee315c6678ce519f231642618907053e018c67a869308ae1fcc56683bd1b2e35fc6d6892682bf057c4ff4beb82b609c45b58aa38df21cea54fc7f30779057600286ed00ee0574108437b856637cc766819d031219947358deb1bfe2f3427f896b11b63a1473a8e571739020e056837b010529e617780d50a661bd24b0c1130b7d1cee37682f30126084a39cc11d148d128643a88730a0e17ec56e811d02b609c40bd445f900e14b21f5c3eb14f20fb21efc2b105822bba14fccad0d8232d45d34063968e29040f08c9b00c61b1c6428c87153e31c435d84b517da0f7c14f845f03b204ba22fca49104e2bf4215c29101c228f21efc73b0e7229ea065c29102b609dc065826885670acc16b8aee853f2134520419988c2114452189bb100e2bbc160887c82bb046c5234063853e066415d84a518e2290425081e107be0bac4038a4300c6117c64080e102b90f7e15d84a518e2087c52484a11482078455187910f262bf42de854b071e2bbc52382c103b2258418a845b18fa21cc28385eb0bb219ec0008c7f17d50a7e25082bb094a31c452081e1135a29ec0988597103d0666250845514820aec2528c710942066457782d703b20f7c15d84a518e212841828a411492066457782d703b2038414f43df92c20c641ef410d822a04321efca4901c20a7e2158a4507be205a0ccc29f03c20014175880714861144031830517fe0d6c0cc83630dda08ba640ca430a520c541a94c7f88f2037263ec91f08512a8e070825689432d1c5f686bb0941258657782c1148626ec53d874f0a59256e4be854b044216f210fcaef148e256c16b89611aea3adc5248a4103c2076400289ad14f60a343a787490e9a209c4f3881701c6160c23d8989164e)))) (q (q (ReplayFast.packedGroup 6 0x25fc4c08b6b0302045c2de810b0176290429d82170a8a14fc45988190142139c2bd857f0132294c1fe807108d603fc257440b916a22dc51f83470c1e102c5a884d30bd22d9243fc8b5116e0e3c27784eb09e213cc29b867b0f2a28fc4fa82fb10ee2d440988a7a8aab1db40c042db85d60f9202ac87f05b601544bf8a4114860144345829504e2047406c866f09de13ac27884f30a6e0a3c51f860f0c5a04c443b89f5057e0b9417584610852247c58586410b95015616d8a4310fe13cc277805101ca039c26480ef12621a2c09d829509d60474052827101c2036433785e509e214dc2468a41051e28fc2aa8b6b02f606042fd810b122e20ac539853b0a8a015402683350852118430d821d15d5172e35986948aab28fc38085cb0e4e229216dc4f309de0144077893109d6047405285e509e214dc22888a712fe10a448f8a410cf628fc3458295023a1e544fa8877026218b430080e501ce1324138826d044a085c16d88b3103228742c1809709ae1552453c9310d1613ac277811d014a13c427985bd160e29042ce826d05b521fe077893100a21a2c27584ef023a02942f284f109e625f42de8b071482167413682db105a290a16dc13b04e20474280879513ea21dc10b8223116620645cd85830af615fc04b82db14a5132626488a718911d8e48b86958ec61a142fd817a8bcb13bc2758a508a4f2b7417a451b8f1a1e3c5b14447983e17ac5b085c1147e0a0c5aa4445915e203c53b426d84da0a2413243018d2a1bfc34b8bc685b70ffc572429792be259452a428b948614b4570887e83ef09b41458264827f182450841398d12371a092c5dd0c662ada081ce6b1ce230ba077c4ef0ac22922057c8d30c6501463368050814b161c2554051852e047402887c70f1228bc27784eb09e614dc5ad8b5304e20e3c45b88b5115e28fc1b689310a52290c416898f13322944255812503022dac2bf81f701dd02763228a2d15fa05ea028c297145e14dc05788b7116a0db4485805113321f245a98a3f126214a45f3898e80a3256c14b8a2f015e22d445b836d121609c408e851b09d613cc0bd85fb16d6060448b88af071e13bc2788537095615fc2b985830af603bc51f8b530f9e1f0c0288a3f066a10a409c8451046a290c3f1860f03861d52028c931148228fc27984eb145e22d445b836d04e22dac0bd8181115e0e3c27784f10a6e1cac2ce80a50b3a29c4228841f0852286450a8027009a013c0288053039a02742238445027e0c040818a55014e02b43ba80990dee0722052ca430bca20b45a889a505f6286450a862f0b862b5c56a88c3083e1fa4342802700b20b6c05240ef89de13ac27889310a4e06440c581af0e5611242148a41045e0414376859d07da03bc257451b89d613cc085851b030228fc3e48b5292b707445204059857e0164177490b852e02bc45a85d9116e0db458789ed0f2227844f9895b142217ac4858b65147d242e294860914851b4e60786d312152bde3698b228d7b1b4c35e44f58da6303c618406d89ea2d1c03643d5981e1b4c1ea4ad38da62cca4e7cc0f0da6273a541c6d3181e2cda4a3c6d3128d236e36988da917f303c45f400789ea2d1c54180068b572d1c27a85aa9257303c4954657981e195a1a7cb47069d22e65a384f511711e8e5a384f50f45167e5a384f50b3d179e5a385e68b5b2d1c27a85ac94272d1c27a8b76896b2d1c27a84b483672d1c0d946c789ea1b1a2a1c4f5168e150a474c4f511d1002e27a800b195232fa2eec6d30bb918ce36986329283303c6df44e589ea329a25cc4f519490d0e6078dc0846b2f0c5298449085102be57b80ae81ff03fc17984e505fa25044b4896706860bd20e7c4af097200d2057cb31052e047427784eb09e213cc29b8b5b03c21e443c98a4103f212bc2558beb126228fc2c185870a96245c517811d0b7a2b4c2ce827102f606045b580b517fa025c3208213047208d437680b708c6072407f80ef039e01a4057882b142502be521845107ca0d6c0578065004a019a5fecb6116c52fae3c987910a9624c42948a4310560db42ec860914212d6e51784ef09d624c425587298b0e15cc24644b9897227e213ec0490e5205ea0d5c27d03560602598c297145e047427784eb14a22c1e4988a1d0b7a161c2554afd922e17ec33f4af7821213bc27584af023a291a56eca43100e17fc570852c95b715bc545429789de0a5a564c67f0cf2107a547ca3f0fc629ee3038be888b7116c070841e94cb044c43b4a51823a15cc2554a4b924a2b1a44fc12110ed0d0e1a1889f14a1284e17886710c1a17ac50f44b3895e2994092c4ab024a12ba203c6e90c4225a42598a8f095d0f5e27a8c0f168e0f5c45f8749080d27fe36988d5166126be54889ae92c31b04660494f8c1e08fc0fa492789ea2d1c2f386c70361239e4988826914b28fc30789b50ea922163db845690eb04c43164045808a21c6089851302f5202608a8c3c816f040405b82f28fe3047461e47499b1222746c546d38da629023a0c4f5194e239a39cccd10fe1187e5248a2f1262215230bc9990c3d17d63418adb0d0d09061208a408ac3077c5b641538e32054c51f455b8226271227acc9b03c23272250ca411986333c5ad4383949215c41bf845c86f729241c5859705190a5e52481df16d904be6cf88a51b41018e0318a4903b2) (q (ReplayFast.packedGroup 6 0x29ee6ee8dd7144529c672f8de516e91bbe1f683e905b21bba52eccf508ad286e1f6806f143529465ec8bed0d761e8a511cde9128a238430889ff979a25ac5ce8e751d0a1e944ff455f926e24c42af4a118412025c580869480cf01940334a019492167410d85bd13e7161c50588b2847707442bd823b1165162616e82be8267162409983ec813b1f1c04e49ed976a2aaa4f3ca470ae604742898bb5095527762d683bc9303135c5dc497f94ba236a2b0c937126215824bec4e109c60bca4bbc2eb07c500d6523811d0069181630287548273374c6f28be3027237ea1afcc0105e218241af4965926228bc4b24973926620aa4b2c70b0a751b9e33a82308dbf1b7c3738c6883db07b42ad48b991720f5c45f895b86ca35d2485cc01047d234e5288a46918710f419148a7887a294a44cc931145e2874500487f870e072240bc7ff117d200e3fd8b8e8fef077c5cf463d8fee18f415c45618ac2291a3cac8f515c91d8e2248c648dc3015452346139492282c5ea424199ae090466c44e7945e184a210c4211586139a346ca0f015119ee50a85bc8c43045443b45f1984629022f2c5d916a515562f886b5111515362a58aa885cf200c173453b905a2e2a291c2eb09be254a10fc21f148d140641b8a3f05ea18042a644f197da1aec2d644ef8dd225a4582441998e2106451f405180a2291a210c91f084110662f3841889cf247c21144c981ce2a32257c0970c8a084a092c57510460492242c40905e6111e6f884031be510663638b1d00d910566c58a431afe364c59a440b9be237cc2048b950db90ffe43b821704210f463048a10878b28fc3b68af4856b0ad414543878eda1dcc17a42e582221212064c6ff0192180457386ae837f044443b41bd871611920dcc6ff0d0506de0dc8685036e06f43aa41b9837206fc3aa42db98c60ae437f42ab92ee25f42464055823a0292028c05103a22902028c05500a213cc138825e832b248c43c40ef86ea0e1a03dc3db083d01661c78b5880ab04740ca8a4300b203bc155807b13ce276c4bf897d126222d445b838f00aa191406c866f09de13ac27884f30a6e245c09f8b5105f627d415f82eb078a0a2c1e882c10ade1bfc51082830d290aae0778059116a22dc07380e50cde13bc29085231892290c51f82fb068e2d44269813e80f701ec0e88a4080f703bc02c88b5116e014427784f30a6e0654521807b032a290c277805101de016449888b5116e0e3c02a864501b217942788537057e0bac16d872b142a28641558195105a290a155c28b055628fc6288ac708c210a448f82e480f727d417d811310ee2d44098860900f62fa414a868a87fb1f5c3e88a5485cb25cc42b85c085b70e3c27884ef148613cc29b878d183e134c30482e508c210a448f8446832b03bc02c838f09de13ac278867b0f2a28fc4fa82fb16c22d4202cc05903a2290202cc11d00b2290c07785e500aa282c06c84f307fa0164521805101ce13bc2798537032a25fc1558a3f0c1e0b6c1ed8877026218b414a868a85b7016452180510a6e13cc27780ef00aa06541558a3f0c1e25fc50c8a1501b20b6c4fa8877026218b414a868a87fb03fc54042db948628fc307897d0c8a13bc2788537057e0b941758461051610a448f897311321d2c5bf42ab94820a3c345419589e6016452180ef0bca0154505893101b2123407fc9310c8a245c415844680b3290407f811300a2016434540ff81ce13bc4fa83db0f29016602c897f01de28944be85e500aa13bc27984f109d62c7c33d8a3f01fe114449886451416039c06c866f0a6e0a5412383fd07b60dd417d8877177604c411182250c5a18040ca8a8109ae253460f82eb05560b6a1fec247052a114458f867b01b219bc3ca876313ea21dc0988223044a1d641f182eb129a188417686be85b71b8440b41958c8a282c4ee891716c61a5434688a280b303bc2f2805509de13c4275867b147e24c43228a0b091a16a43c7805906ea245c16d405980a213cc02c826504f203bc4988055141617942de859d091a13bc278850109d6149433d8a3f04da114432280d9122e2d8428d8195088d0b6e5b08b62832b069c5578a7680b303bc4988055141617942de848d0f1e16a427784f309e213ac58f867b147e03fc32280e70a6e0a5402c83db06ea21dc09882db0c8a282c38b819485b718b4303819480b30a54077859d08a213cc27884ef09d619ec51f80e70a6e1e5402c89f505d621dc09882db14ee0d1a16dc62d0c0e29dc1784195922e2d8a02cc05907c6088c43b40ff9262282c27784f30a6e287454080ff16c2307a07fc001101e288c4fa405580aa0744520405580a21a2c14a8271023a03bc02a887f1486102c1478a4080ab03bc49880510d1604ec14a84eb09de0474052827101ce039406c85e509e614dc264805507b60dd420c841510ee04c40ca8a3f01fe014434584f309de0474073805507b621dc0ca813106ea0a5427580a50a6e0b6c4bf875914821a2c0ca8a3f04e2047406c866f042e206448b80970d2a0ae435986ff0ebe155216dc4ef09e613c428080510d160474073805507b621dc0ca8a3f08320dd407284c901de24c409d84eb014a09c406c866f0bca14dc2de8b07148216741368217044622cc40c89170af615fc04b8a530d2a0ae444186ff07fe0b6c20340ff9486183c3168be10ea6) (ReplayFast.packedGroup 6 0x112430d8a53043a169c11d40ff9aea245c5b087ef12e6293c48381c91b2e18ec6d68a3919860d0c157892b19ea115c6be8d931b5225046eb8de9128a23845e684ff0d7a145409c88bf0ffe0ef43f9869314a232b454380ff04620caa0e4ca3f068e1d0a050c11d0a2605ec0248a6b02162dac51f8a730142025c32288190dee08e423181c8848b20b40334213907228fc26986eb17d1083e1388a4118b607441328295160e019c523811d147e183c5248931027614dc1a8834d105a1a4433780e701ca245c5b0897304260dd41ed82fb05e218ec51c80a1041e0b6c1954213922e114408e8a3f0c1e24c414a81d104e22cc4214897b1646083c1228ae3042628e2122c32b13e6091216dc6b315e9028629b851314d6042c29e85450142150463186b3147e0ae416d838714f90cae48b856f05ea1ff456b4213812e2062107ca3f0dd21d4c3b682a102fa06044a985fb10f62b42034c8750455019e5838eb714922f6415d8bf7097209c45208c5b17da1aec20c8cb703a2099409d86c118e228fc6768e071cd614dc7468a431b160ea434880e701ca291c08e8b6104260dd41ed8dc71cae083c13881d104ca04741ba869101ce0f6c17d841d147e316c5b089170cde290c228813b0a6e144c535887116d6042c195853d0a8a01a40338ae106b61bb417583cd079e29dc11582f100fe18ec052840705b5083e6ba8a011b8e317c1df80cf0e8213945ec82bb17ee12e465d88f119da315c65b873919f231642618a4f1b2e240432b827103a2292408e8e5705f6245c348866f1d6e0a243608e6b1bba3a341078c5f077e033c2728bd905762fdc25c8cbb196e1ce467c8c59149e371c48b8a4912623adc3a088f118ae130c35d8e6b1bba3a343228ae30c7a146c5b18cc30c620abc33282f519ea0f5417f845701f21214369420f995a08ec3318ce119ea115c1078d7d046e08e410b8d93138221dc4e78e7d1cfe123c2708c78841f371c08e86bb04e233b45ec8e6b042220642bf8097041e28e45b1849d07aa18c4332421384e229040e8826514861a4451f8c7118b62fb45ec86bb08322c1c523811d08a2362c75b8c5f077e033c3a084e505762fdc25c8cbb11e233b462b8cb70e7233e462c84c30d82381c7358ddd1d1a084c20b8305068a0cec41f8d751b3e293c4818d971b5a0d0c4958e5716622ccc6e383d51baa39f473f8de90202259c4b484e3128a2b7420586110a8637fc6708bcd19ea1af422b8b46842709c452081d104ca04ec521869101ca31c462d8bed17b21aec20c8b070752291c08e84511b163adc52482bb17ee12e465b86c119da381c73585371d1a10a45918d751cae25ec6e38a01147e09c462d8b61023a1a443378a4308a2362c52489311d6e2f6415d8bf709722fb435d8419196e0744132813b052a1b046388ced0a6e084c48b811d04e21a443378eb714920a240e886c11d1a16342ce821b150212bc24e42139986084c17d87110dd6168c4fa89890eb2019416e899b022e302c03785ca84272f6415d8bf709720abc67a84571d1a0cfc04b863b0c8a084c178821912ee29da19fcc5f077e033c3a084e517b20aec5fb84b9197623c462b8cb70e7233e462c84c3149e362c6cb89011b8e195c59e83431baa37746f489450c22245c52186bb1cd628e45b184f51b8e39ac28d8a4d0c6202c433283e3067e0f5227accad0d261fcc1de84151282251c4708e7d1cfe19945e6896909c60bf436e89c109e92d1e28a8d7d1bf6364c6f28b359b5225046e84b338b060e8c10a4b318432086c1f14a018b0e282c108820b175208dc59a80988b972dac179433f867e367a24ecdc7023a1aec1388ced17b239ac51c851b116615fc10783d51cfa199424e85ca92f7160c59883ab0436085241fc45108520d141f545418b0e282c1058ba901310ea66c58b071d6e29245ec82bb17ee12e41388a4118b62fb435d8419196e0744132813b0d8231c46768e070a6e3a34348866f01ce0394523811d1cae0ea41ba83db05f6152c31d8b370b0e282c1058ba90132027c2a081070a790ea6676827118b62fb40e882650d22291c08e80e50632290c2288d8b1d6e29245ec82bb17ee12e435d8419196e04ec3608c711c0e39ac29b8e8d08522c8c6ba83a90b0e282c1058ba911660eac04c82371b8e2cd21d4c11d0cde290c2288d8b1d6e2f6415d8bf709721aec20c8cb703a21b04638827119da3a3441f88351066245c5248931052a28fc2ce821b14022a044bd8c1f00c6135c45988190dfe0ea404b86f310861a1241fcb31107e025c31d86450a96206417d82191665041e083810b03012cde48b883f0de621146ba4b35813e27042a083d50f0214f2599c95913e920fe6e389170d762f647358a390de620fc4218da114e619941ea4b318b060e7c1d583e904320852591c513066a05ea1b5cd9f06d63682587c41512812c1e1388a4103a20e2c2cb869101ce03944f68a468d5f1cfc17a42458d6609143574af58c9a1aba534ca6909e92b9e487840c817704ec29b80ba95c3290c16c836106b52b766428c8717060bf41c3454795862ed21eacc5f077e033c27282bb17ee12e465d873919f231645278d970e8223c462b88ff120e195c6ee83d5139e10242238d93170635f42a18c60854b02b417740bb821602ec151c53d05460a942a34ac384e22dea01fc03f02f5))) (q (q (ReplayFast.packedGroup 6 0x37a44a286111cd6105454189411be237cc2048a7b121e30b2207c55b13e9103608089c3030205fc4b48aff0506190457e4407948e15cc1c58407148611441ea8a47071611fc206834515260f8c0568a40881b291c23e847f148611444fa864a880f066c52043d58b2e29021e7c98915f22632094ca4103a604a440f43cd92fa39fa1d4c6c7196d0d460e8847a869b1afc631433f949224c438e89730bb21cac50c848d14061c6c338836d157a02c452089e302a6245c309845106a209c41f28a1116d604043764335949224c452088250f72278a199c825065730ec4c34325931a266c255430985d62532180c067147e0c045208067147e1c541c581d70b2e157c4138a2f06f6291a180ca49145e24c45ff42db8fc62f2a154c1d1116508d63638692836f0dd407fc5a10ddd02de35f888a814337c46f9840901fd019e1388067029a29040e8828f04c9026e55b8653010b208c319406798be0efc067874109ca2f6415d8bf7097232ec4788ced18ae09c47038e6b1bba14dc7468a3f18e2290436081d100ce054c0ac815507b602142158bed0d76183c20c8cc309420abc67c8cf518b2115c2618acd01360aa47038a3f1482019c0a980850a6e07442158cc319da2f6415d8bf709721aec5f68419055e33d422b8c5f077e033c3a084e5197623c462b84a119f231642618acd013624c4307815902aa0f6c1388ddd1d1a11441a8834d08520fac20f891f073e19bc07289f51b8e00042c48a47176a3adc4168b61104e2c9c4ca899116ce28a472b80a10fc21fb405b823514061d2c2e18a55124606da154cd891b2e2404523882d16c21fbc4b98b671b5a395c1a1892b05b62eb410e8eb70612395c4988a3f104e28a45938991132a25cc5b0882d122e183c0e882711c0e3774746885910d22d34515828b10f210a43ec82eb100e0c04219866f07d60afc3428dc71116028405b82a90fd90c266ba8d7d1b2636a44e789411cfa39fc6eb84e112ce37a456e894511c229443088bcd0fe61af41de85150ffe22fc09c42db85f2039460e81c8843b165c4f6420f815a20720dbc905110102de08e8a3f1cd6025c31d86450c822064178820b04721bac24887571cfa118c3698179066a35d2050ca291322265451f8b6103922f1c3aa863b0db206dc11a873313a61ff4357409b83a20dec523408580ce05640aa83db02a629040e886c118e22f6415d8bf7097233b41388e071cd614dc7468a431b1611440428a4300ce05640aa83db148207442cb80a113da291a042ca491d6e24c42158bed0d76106465b8a4701360c44182834506762a4c4fa8d7507d6367c28780ad010a098c52c839f020a0f8c72b82950276371c2c6859d07aa135c73e8781181a040429e890f064a151204dc153126228fc0aa815907b607442158827144a28a448b8c5f077e033c3a084e517b20aec5fb84b9197623c46768c5717da1aec20c8cb70e7233e462c84c3148611446c58c711c0e39ac7468429083e19bc072825113ea00042c482dd07d60e7c0828dc7016e1f8466182af19ea115c5668d971202195c04d811d03a21b041388ced1bba025c32288190dee32b4105823913821a4c24887f31cae39f4184409b841e371c62f83bf019e1d042728bd905762fdc25c8cbb11e233b462b8cb70e7233e462c84c3055e33d422b8acd1b2e240432b811d122e074436082711cd6377451c8e57166e161c5058cad047622cc1058ba90d2608dc04c87f31382026c1de840f1afe364c4e78e7d0cca0404573420f9312264411a8a03160229543428905043902de1cf8dc7023a054c4988a3f104e28945148b61122e317c1df80cf0e8213945ec82bb17ee12e465d88f119da315c5f686bb083232dc39c8cf918b2130c6c58a4303a21b041388ddd1d1a02dc51f8b6106660cd4194817906b601943168755039204c4117823905b6118a05bcd75149e365c4808657016e0aec5fb84b90d76106465b81d10d8231c451f827119da39ac74680970c76191432088190dee072411c89c10c02199472b83d4816f28e472b80b7122e395c51c8c5f077e033c3a084e517b20aec5fb84b9197623c46768c570d76106465b873919f231642618a4f1b16365c4808dc70cae290c3608c711bba2cdc66189c9055e135c67a86dd08ae24b459e820f1b8e047448b8bd905762fdc25c86bb083232dc0e886c118e209c46768ddd1472395c3088b370b0e282c4e48cad11662ea426b82370dba270453440b793122d9c4c88cc3055e33d422b8b3d068637546f489450c2208d42c38a0b139212a465688b31752135c05b86dd01f229a2192c41108190c261de89cf048b35fc6c94235922e2b94379890d10c22c04342421d90c21cca107c343152d072e2c38a0b042212a40848c2081ff243c54240a18b2e114407280ad0c960d141f14067948207443608c71147e317c1df80cf0e8213945ec82bb17ee12e465d88f119da315c1388e071bba14dc7468c5b04ca2fb414a86bb083232dc39c8cf918b2130c5838a491d6e019c3078a47023a083c6c482450d2219bc07f827114821a44072866f048a0744132813b0a6e083c29c853f0396316c14a8b0700ce291c08e8a3f0c1e292449882890a2629ac0bd810b00922d9448b8973066a0c9405081c906ea110431d8429046a2bf434a8a2b043a0c2411d87d70d6e28a42e1421d9492) (ReplayFast.packedGroup 6 0x20b418c818a83e711440f9864a854b0a543ac42a385fe270209dc13b077909be73e8e7f0cca138c270879684c32b7445c422b947a0a0c5bf4229975a097a09bc213026e1d4210fcbd918be2fb435d806c83db052c0f641ff949207ac14641e5986a29020e7c515098a2b4c72b8e5e837b131473a41ab976a0e0a09dc2350fe504de5218347022320345a7410792ba2c0205ec2eb157d01be4b48afe80ab250444e8b86807b03642344035806a01bc29b8a2f007a24c4412403d807a00d40378055017903566c980b4817b1c5451f8531148620b40a98a47023a28bc520859b04e207440e7899b189d015601a8715007a28fc2988a4300de291c5178537126e11bc5d787b900a901be01e8a49035606f201aca41007a14dc0f28107006a05540ac806f017a2d9c25d821e817b166c41683191486114405e406f82aa05641ed8a4103a2166c29b84bf096e01bc25e8a410b3620b45218451026e11c4523406f96ce291c08e89fb095203940884035807a07940838a4103a209c42cd8537006a1a4407280e713f6291a01ac0d50d22039c4fa83db05c6274418c841b0bfa01bc4cd8034820f079452081d104e200f42cd815304ca04ec1478289147e1c5c0ff869101ca039c33784c101aa27d41ed800105c627441a3841b0c762dbc1f58b3101621dec4e98c1f148e0474599823b1166041c572857f172d07fe52081e502a60744138803d04ca0a3c51f825f04e2291c08e8a4103a204b42cd80e501ce27d44fd83db039e27444cd831912621c8a0f2ca4103a200f42cd8a4907160a3452341e394821b0467041bd9492164c0de41dd86ea069c1f641cb85820ad20dfc51316f106ae2378a46831f33e462c418b8c3a192a0a7cc330982087a09bc15902aa042202aca47023a12343948055096e12a2099c03b175504a664784b8822302b437a81ff0455042e0aa812c82130f6c63b40dd951a06fa06ac11116e102f617483db05be31da055c463190d019e1c98c74807b14dc033827f01562924498803d01aa28bc3098a41148e04744b9882517fe2ebc0a9871d06da28fc0c085d90322062c4f18729017a2a841048229012e02c44d340d5807a02ac03380d901aa2a241478a4081ab292441680d904fe14dc51f80d502a605640aa8b6707b6291c08e8a4103a2175c215826f04c62eb414a813b0c1e2f1c06e80cd095615fc05d84b281bb0f6c3f485d10ec6298c2308a7f087e10f40e58a7481ab2fd452040bd844e082c0588097134d02ee2248431084902d66d4894080bf2924505878f091900f60558a491262019c521803d145e29045ff8a3f14da017c18b8311135d017e52184510fd2053c1c489ae807b290c033803d02b205541ed8a671526175c520403d81b2114413f8b9f04c22fd40ee81db1526291c3f483db031e00f402f80bb02f902ae05580b5145e078c52340b5815602d45238573023a25cc416806704fe14dc199836d05f21584416833302a60c945d783c7176902d605580670a6e290c05a81530356291c08e8573066628bc0f140b5948602ac033853701aa0c641a2834b148e15cc0848a2f07160c5c18880b513360f3c49b80dc816b0e2c5238573023a09fc4698b6b030212a423f8bb5021602d40998b2903ca022450d8431087a085409b80bc82130c645238573062e0e2c18881290211078e1c585730c2a29020d5c319017104a649b893101bb2f240f180dc8213291c08e8573064a2ed42eb8a4081bb079417740d59486019c05cc38b14cd02ae033853703be158405587f702a605640aa8b270a66291c4cd88d308fa2ed406a88b1015a2902055c56103be019c13f853701ba0c643fb8153029a05640aa89890a66266c52388d3023a15cc23e8bb50952035405588b10112042413180ad042a04ec05c82a281bb290c3fb815902aa14cc53340679cd6377462f83bf019e13943a085371d1a2f6415d8bf7097232ec4788e0700ce0c040d88917148e047406e838b07aa04a449b893108c904a61808067148e101c29b882d079e266c08e857312e60f541c58a4103ae1854517882502a61c741b6827103021764451819103161cba06eca491d6e28bc4988bff104a184c72b8c7302a61c6c38e8a4119861284656829f094a1b0447e8cfb0d8e316434984c30f6e115c56680dd149228bc19a40dd81ba20b43f78973189e2ebc59789a3120619c42ec89950c761cac39484a9067e0d346c48d751b2e35f46d68d93068624ac4e78e7f09c20d4206eca410a6e20940a98d8b1b2e240459e834312560a946618bff18e629043608537104a054c08e8e071d1a06ac1c483751b8e0cec09480dd188d0cee72b8b3d068637546ee8de9128a18440d88bd91cd6317c5f686bb0cda16b41de8415150625046f8840914f639f473f848f081906ae52185350a3e11446c586c10a6e20940a98bff18e6395c08e8e0717b239ac6ee8e8d03560c64182834506760f3c6ba83ed00de367c4cd8d7d1b2619b44e78e7f081a39f20d5ca4308a206c462f841f03560ef407084f08357290c2288429167a0d0c72b811d1c0e39ac6ee84151282375c53d8de91cfa39fc4a2848f12d2138c26f86110356102c5418dc70e0e10d452942a5854a0e240e8840f188d0a96521845108820c5c18883450df60f8c2ad82a48883290c2288589083e074420744119cae2cf41a18dd51bba)) (q (ReplayFast.packedGroup 6 0x19bc20f47f78b360fba1afc4d306bd1f5e15d84cf18f604a40c4408b812e022c57247cb91362f4226fccc309bd0a5e14b8e7c8bdf249432788ec811302242f746fb908e1bea384cd750fad1c0e32083568d8f28bc554435594860d5455d835a8cfb0a0c08e817a8b6b0fa423085b48cc309fc58d459f93ea2a4426545118a220f2222bc82d1336141c62741e38576133c63d8129094a1b1c0f18cad0b3e115c4b088848a07141c5904357922e17dc33e406180c2291c23c847714821c0a13aca0f04ea0d5a030ca47148201841b0810d0e0513666e98a7080d7136403544ad8fc61c22142c503050a12b22f7c11d171915265248581115510fe2a4843e88b311642c8883c89371764246436187121fda13ac36104e9126632b892c82d71f2c0b5427585b20d72075ca0b0cc1018618a887b148e11e422880c300c2059c4fa841f0ba20f6c196827480c32904461866d0f9221ec523849b093211e445f845110d229241688529145a245c2fb8c43012e0a3c0e8850f133221d442385e10bde2d4c11c806101d5230e29a8a40917f21a45178a48916329243c48a0b0ab901ae376806b05e514e640685389103166c44045ef8f261e442a585ef05d602fc1bb88b08bdf0d4c032806105de000460085ee91630bbc17b85d891572874395410d83a60432440c2e900b91bee17786fb021921ee5238a3490f31f245f248758dae083404b8c4290e7059c27d416b922a05aa42fca490f122f5a260cd7d0f3a366427289011bd20d0c4a284c082d7289c503885e82c706c409440eb82d6058c075406b811e01aa438ccb5174e2972425c581171d136611b884a82d705ac1a9435786ae02a21b1c4d91cf90d5e02d836306ad21a652081f9148d214e2fb89990a9621b2425c11b0dad05ae05f82ef02d603aa41fc0fb0dd920ae49c882a8abb157458a848c907333842f24415882a291a411c93713051b6652786d88da7365c48086571afa1b4c6c984091382273a023c047143d1096218844908491ffe4f789e913051af66d6834281f339ac07c46af9afe1e746c9834310461aba07cc3330ffe186c6f4894511c218445e686bd173a145473a813912ea22fc07c88da90471fbc05a481f8a0e1ede13887b688231044523432b8656260a400c25903e51fde18885888fe7290c5438ab50a4d1f5e5218d890fde205a3dbc11d03011e5e4e082fd18351e56283811d16ad0a361468a468f0b2254576477195ba0f5a386ca431b160d9406a45538aa61dc438642df86220b7a3b6c917090112b62bf88c288cf12b423345338b2e14cc2b346f5948e11d428388d281a7267406986f48d47290c49286a28ed3290c4088925169d183630686728a4f15bc29343ed85d623741f646438c861e52301c28104662b92064c187019117fe521856f0bfe180c2c7474393ea17323a0c28f096d0f3e51f87e3079d1cbe0ad8bf489d32b346cb440d9bfa13a2151c2a318350b96320840c82af055c17244c78aee0de40cd4497892e131a381c9f509e1019e2cb80668ddf18ec37946e58ed21dac52a46df8366129236ccd970d9b36b42724395872a0e5c4fa82288d6f05345a2465f9aea0cca097cc71147e317c05a8333025e0dac32f46af8c36288a0f1ccad196a198c0f146719bd637fa0e1cc850386321a199c7a7016a0ccc3f78d8b0ffd197e56e859f153d02ae0558c848c97114432542df872a0b7a328c14502822a3a31ec015001a3102319c9350f0a1b7a09fc82f0cd604fa318c1df173d130e47e84c28c4f315c261461d91fa23fa2eecc5711fd12b62ee84ac892f177424b4343868624aa30dc3431bad13961a18dd48803100427240cf819e13922f2ccfb18b112e664884b88b97167452041958fd6065210ec1d70439170e51785e48b5b2a4453c45ab982629020d5c1ab1491146e57d851a8b4f307c37243c7878e29222b2c9ab12c9032e0f580ca8a2f292c521427d8a2e09f22b0c65f149107e60eb81f88abf068451b455b88de30fa2a2cc53147d15063898c388a7f05042b2453d851e2fca29cc149127914d60e889be83db11fc0f6414f829e39aa27ac99b18310f56238870286ef22d453b436786ee2e420c4c189148104e609c8366855f0abc52043bd87aa0ef221fc6cd087d117611f856e881f14dc0328a6d03910a5e14b8e7e85a715cc22e42bf85a60afa07ccd9f1b4203e42078e8489e3053462344df94260ef21e6c3cd1cf913664af8e7e898318446ff89fe897f0f5c6e944bd99c222120c4ccc3055d03260c480c888af16ac22b44bb90e62c2443544b784e23152259c27103be0992257c869109617f224ec64f0ccd123e0e8842a88cb15cc556444192d625fa21fc54b10060bc220acbb511a5103e455826e881b23d444444078d8e198a148c29103d628f21eac7a30d821fca1e7c6070c590f1e5128a070b790e4e54983ab0a1d04963d2865302490d3652184d306990e0e0f5842a86a31944313434d94862044525434b90a62a921a2c923121a295219fc45109b10cee5fb84b8866b215c14543339b562502192c2eb0211011613b81550089084e521860f0426252c5a74301944a26543eb880085ff1bfc3ad86848137397c3d28e710aea3a042ee809a81732a4c05c414b8296156a0caca43142a1f8456f85c3032a18ba160ca49145e184a15aca9305ba10a41cf83ea8317) (ReplayFast.packedGroup 6 0xd3c0b180cf1976128415785e5149e096412d8a49023a27144fa800b11e218745208a2f01ce381c75b82550cf2093c1ed8a0f0d82221413e809d12620b2c0bd8b6b06b6290434686ed0b96206439580970f5a2bf2222cba908c50dce222837287a32bf4621817a86e72924517871f12f61eb42ec85870bd630a4105435b85860b52165c9170f9226642fb85651886290c04b836108a20b7440c82d105860d6c376837310d509f62838e8d1afa245c08e8a2f08ae290c6c583611b2e0b44251849f0592240472b8e7d0a62371c7358657167a1b4c6c984e51bba2bdc4578899016a0b945d482a2830703845f686930f4632b44998c5e8093292408e80e501ce096c12c8255049e144c02481830596093c12c825b01ce03940c180490a26292408e825504fa292408e8a2f05f629944e28131135a19445a889311066126a13ec9f507b6274c00082c705aa290c41d86490bb22dac13e861e859728fc4e289f507b6274c00082c705aa290c41d85d90c3e172c3468043174509f62e585aa8307144c524811d0b0e282c0528ba909620b2c1638815128a0bbc179870b14ca27140218131147e06143f181c5113d01262898a49023a28bc07280e704b6096412a8679049e012406c8a4901ca039c12d82590cf2093c3da87b914820f4452087ad0f721ed408e8a2f03060f6c53288fd026228fc49889ad131e19443ac827d0bb21c9c4458a6b0d660e1c1c782e683071144289859308520bbc53288fd026228fc49889ad131e260c3ac8c4d00a21c9c0c143d1948626344fa800107a21762024c9d10092292451789cb05de273c52040499486274c17d89c5147e12b40bd804916ca2d444e4497b949224c44bd49d381ce0f6c2c989f493a3144c5248a2f04b6096438a871d0e3628fc5a889c513ea0b1c370855c938b271452049cf91fa26343f18a3e93970b1c4b080511899263653288fd026228fc2d9c60f1319060e196817a805b00b42d9803b030527262898b6b149215744988a41014a278c16585aa913f26b43ac410f821e227a4dfc11516e1249e6398a3f17b21aec49349b985e22cac30647a9990e321466b8cd904821ea423147318cae073a285c59b16dd00fe2858847023a00fa260ca451b921a242604281850208cc3984593858e16222b5c5930ad526be1bf89b6926703640748a2c86af28b43ea864515d20d5a22cc2930a4a11620d2c9331005068e51f81a314da06924c5c8fd14810c8e49889ad131509ee13d8322867705645fa431b8636000c19d41f183e229924d1c3150c95267e177884714c9134652382c909a1263651f89b50c59261e17585ba88d32eb423445cd96d217324b0c9311356260a4a5c93113562cb2410ca1d12f62bec4104939816a374423349298a2a1a246fd45ab815202442d544a98d860a5a084c59b0211040651f860f1376168a07bc0f7020212a2347ca4305b20d6c07e864d87d62902229c9b908a5189645b868e88a724a4312433d88a60cf231ac27f0499184e5248b510c250f0e31a864d078524360e88273167d236e2c1893885a70b4c52448ad8ae6077c459460785e2181c50f44018802321406783bf18be2a74643427584ea290a128caa704a1212e4a58a468faf272c56b435f86da0d7a25ac4b50fad1e660a4884a83ab07543cc46738f1225820a0c1410ce5226e4868a449103226c51f467d8f9219f2298c53111011c4e33684ac8c1b1c4c30642e585ca2912321c64314891db63b68a44900722b44014899915e2262415ca4910aa2c44246465d8cba2922243c70f11b505ae4cf816a821b11e408643bb916a20aa180ca0906010b7e24382de86770eec6f841638676058a4bfcbb1148525ee5ee8a4892ef007400c8b8292eb008c00f8b828d2b1a0c141869492e716841f54799815a1e624a2c4b1128a06024b2c311062e2a441888a93175a04b2040c9990e0217f2015c0cd00560202018c35d00620d4a2ceca47023a144c3e640e381c6069a1ffcdc9118d0946123825107fd04862ce8877143a048407f43d386a60f4c062807f13e92486062835a8937126c524435b94860d6c536835c8abb157452446cf948a0b3c36748f985c21a6229dc9b50a75034647c892101a125865178a94830700e40c1487b948e160c52382c910f5257e4238a3492bb10d421681ae929725f460482f2928f04742c18c050fe124ae11c892a877737cc20483ba8d5b1bfc17a864f0d5925165b58a609283016c0cf4503974a039407389f5108e271a236c46d062a140a49eca43136a2b6a49cc093041924ae04982088ce720d41b68672922b2a34345402f834600bc1e9486990d2261a486c09307ee0ed2099c07502660ee20ffca49071607fa47fc70b1535119e6f589450c2225ac4688467015e1e947428e75173a2f343448dfe8df3074413886f88a13056c1368a530a1228c247ec1d102c204544e2433b82521d9c19d4699926a26b434c48ed9376224a1f3c2eb10220f9a46dc7910a9d1f5e3eb8a5c91870bac4e348bf9bfa1452046c2830f9202340af8b6a91572b741de489b8352048c0d143b18762291a290c5370a4214a44a686eb147d21ee523811d09a121d62cb8b8090d32c4c4c24227850609dc33f41cf89ca37a46ff892d179a13fc6e88a471bca37ec0e74163899e28fc6398c7b02c501e6098822680e701e403983b2907b))))) (q (q (q (ReplayFast.packedGroup 6 0x87c65b873901ae172c5208cc3055e17942618bff104a28fc6398537135626840d88a431b160fcc24280c1148a371c05b80a9148611441828274815332b40f18d750d8202a44ee8acd1afa0dac587879d120e1cc206bc0e7009203944fd8bb50c3e161c49b8a49145e1cac5228c1701b22f6415d84cf019e03845f686bb069e058c65d802f043e32dc39c8c5f049e095412c825b108e381c059800b11e23adc7358e8d1bba19e45ff8825147e31cc29b89ab135226840d88a4303122fe41f985e51aea16842618a4f01ae290c22882d90c99035e1798a41198601dc52887c1048228143ef88851cae24742608ae304dd030622881b6816f245c18086bf109100c665681e30d82277459e8b0f039d00be127825504b2096c02480d901ca039c4238bb50166292451789370cf200bc00e8031149228bc3898a3f016e159452440b79486114447f88250632268405b86470d1d00c6395861f182e29142c385a1059a0ee41d9891f012e0482017c0e7009203945da8a49049e095412c825b108e02cc49b802f00fe27d401483db018a03042b28a4308a2035c01840c19482292451782f3014e03042b28a42805f29245178713148208bc0a58537005e1bb20a5c617149104862fb85d2816f17dc3e4816b016d035e29b8616818311444ac83eb0b9616843958a448167292451780b30e26283c51f40b3949228bc49b80a5104e28fa052ca2f126e04644cd84f506462204520409f8a262b3c31e854680a71c2c43c4029819a00a417740498092096420e82d30092014c521831501ca2a4c12c8a2f12622ffc51f814b1481026648b85b080a7014c5178049083a096416940918b020bc440687f5109e0a2a046cbcb147d014e024841d04b20b4c2b2811d04b6115c4d5825900920394046805301b2105c18c8679049e2dac0c0809906320bec53281310122027c3f185410c1e06345a8862d078a1d4c30587af0ee6025c2fa86b30a4d027e10a8a3e813327d44ce81210182258462788b7044207ec4988995132212ac3d78a450bea1afc60a408d86320262029c08d00a5026618a8a9312c21c540c28a3e811b03643e38049083a035c20b825b04b219e41278b6d049a026404686450461023644d82cb022a023204cc04901ca0c644fa899d0182313c08e899b09550236310808d0e2628fc47e8a40811b115c36a405381b2039402480290632096c12c8679049e2db4052805304b22db406c804904b619e4127808d013209645b6858300920c6412787af12c22e9422b87f1075a0ec204cc231012e18ec4048120811b160c12c8b6d0092105c20e831904b6093c44d82cb01321ebc3e48961103e0c7422b811d0fe222cc059808d05e502662c180a501ca0124014831904b6096433c824f1482026418e8ba50df604540878a3f0e761c4c22b8b6a8133313c5a9847b147d014e522824d023a082c5d48097013208c404f87af0f92014c4b0830d174a115c5c4804d0cf909362c385730ab908c66218afd08ae2c62090c0e5063227d44ce800112950296072804900520c6412d82590f6a1ee44b08a41063a2e9437d8621147e04c44dd8bca809301245228259014a29242b88562814b04845218a2f0092291412d8259049e0dd411887150e1628fc10a89f505920b5422b8073014908c60908a43009229144168a2f04b6096411889f512c221ea118c21514ca28fc09887e30b6508560a58a408243012452282590cf2093c090821504621ebc12687f1012e17d2118c049148a08540908a2f04b6096433c824f01b21fc404b80930bea1f2408e84450936247c1d286950d0a141c2fd817d04620afc4e188e7147d08c64fa823111ce28fa24dc44508a210a2222c04906ea291213ec57106f209f210ac049042a19cc51f82590296290210ac215148909f62cb8566824304840248a4504b60964127849d126209f40248a4504b219cc51f849b13ea0b243c48a2f088a162224ec7f10b06047445980930b06266c4cc8945059a07f224dc14b148111161c88c1687e728fc0d6894084fb04844c889950d7d08561c389f4830b052c52041218d66012452283f3070e27d410a827d04b609640248a45070e27d4532813102260dd422880d9145e093c3f186730fe2262c04b8093135a0c8c52087590a0e04842318185011a0d6c2fd8ac884fb262c51f421584b609640248a45070e27d4532813107e61acc35a8215147e1f8c222827d148111162228a3e842b09640248a45070e27d40a58a4080e729142c1811d012601cc10a4445935a24c44c043f38e2a28fc0248a4504b20e1c4fa814b14810e1e164836086b711445c242cb948a0dd41f9427d84b609641ea89bf13e908c647e8a40843b141402884fa83071acc47a849c814b270c3db40498092039c0728a41013b0e2c10e404980920364524811d145e096c12c82550cf2093c04e87150ce62d840528a490fc61c5448b811d145e0bec53289c516a204c449889ad11ce1d6428384fb00a20b440c1814910660b9c42987d7131e207c42b8a73070d060e5a88673023a28bc32485d905e2207c3948231088902964fa80010c9217640528b51127e1cac2e588e70a0e13ec5b58051058616aa052c715149204745178a491262239c2ae87290a0e02945d482c31289027606c8bd901c21aec0248cc318e62fb44938a3f0362060c6ba82bb099e) (q (ReplayFast.packedGroup 6 0x7a43cf43738042006413986ed011e074440c436b82ea17243cc4359871615aa02ac70d00aa02d21a9ca4306d20d7219cc93510610036009800d0a560f72191c2c709550c4e52288af14b50c0e5238015058e279a16dc9170f950b56230842885a70c741b342bf952204b417742af8f221f8c43c429f8d021a1213ac1b709e1096e11e8a4084b337c44828df284ab362c5218185120e256c527424f8a0e047410580970d29090612086f482fb183c0be424185a21bca11bc73311060b4437042318f26269a116ca4305ba08b2117c15b0d2108b618983528453177c3334221947e31c43b38140843f12840c7421585420a743ab41fb84e208a20f2c8f50bdd078e16d8a3e839f247c52c40778032008403b41b78052291a0d6c4190d2506a63e187cf14a9067e38a89ad131d06662e585f0831b0e6c1cc820a8313330c66541859202240c3a48d96830720444764181857612920bec9250d6105ae0f28a5c82c71b94181414b933a1fa2088c1111485050663d8128826739f42498a46824706642e2412185f61b6c177811f09a101a61168068823711bc2ca4119862a03e651780d792622ffa06ac2890526294a068c1d104e6098a062ccc30779030e6678ce4816f290c6c487ef01a902ce4da808c8153113c1f883ea814b0dd44b94073945e1ee43c9879100e5024e3448a4480ff00a4523405b8052291a024ca2f149100e65d486d4806319040c14029809200a4524847d08fe27d2014c0e50052012449b82590cf2093c07380d901c2211c5178031117a22ec1b680391356209201cc029049e19e412a82590092039c06c80e1006222bc6e48a45108e22ec45e836d1c0e2f6415d84cf17da1aec1a78163145e2ed475b89fb1cd63a3449b825b14862ffc4128a3f124e14dc4d489a10072105c48f841308660f4c6ba806500b605042e485d9148220ac054807f145e1f1c3198a210f822b8c17a87df01a21f9a03fccad0fe21b040498097079a23945ec82bb099e033c0058bed0d760d3c0b18cbb11e232dc39c861d0bca293c6c58d971202195c5218cc30d2622146be8b3d1b26139405986b30546395c49c403981b20384024893701ce211c517824f0cf209640148031117622f41b68a43071e00e44cd89850632114421440398092039c014824f0cf2096406c80e10062290c4578a45071e0f2401c82fb1526114421440398092039c4238a2f126e00a4127867904aa096406c80e1006222ec45e836d04b6209429b8bff147e290c4578a45071e17242a5814111fe019462580a5033e01fc4fa8a93018603143838bc106b200e40d740b38bea1eac35440a999860aba01cc579026500c6703884713f639ac5f68bb5126e28bc38f87b90f221e4c0398d8b14862f6415d84cf019e002c35d834f02c632ec47884a114822084661829f0bca130c3608cad12f6161c75b8e8d17fe152c51f8c73124e21a447f847b0d26395c62f801d00420dac44281b1023a0f344838acd13ba00c448b8373149100c66cb8b0f148a37246d6861b1ba2195c233402981ca0124014847d08fe27d2014c03900521ee43de8ddd009224dc12d825514923adc3c487910f2632b45208cc30d8223a447b80e701b2038442389fb17b22fb435d82bb099e033c1a78cb902c6128414f85e50986381c5ec82bb0d76133c1a78163053e3a343608cad17fe20942a58a3f18e6249c29b89ab11fe395c3498a431b16317c442845103620fcc4ee8acd090a35fc6cb879d12020d0c01880f91b8e35d41ba8b7280e7134c4b04071823a2daa01cc25504b2012401487b9007229045078237147e08bc098807f135a0f3c2ec800113e900e60248a4908fa11fc4fa402f823630aa014c04904b6095412780e701ca2ed45248a2f005e1c2c38a8a3f005206a408c84571486068c0918a40805300bc38a8a3f0e16039c02480e5176a2924517825b0052115c01c81ad0f6d00e6073804901ca2ed44fd802f0e1600a407080d917b20aec26780cf00162fb435d834f02c632ec478821f196e1ce438a8a3f0362317c63981890bca130c38e871b0f5e3adc73588471d1a377449b825b04b2095433c824f090a00e45da8a49145e24dc038811d16a2184c24685870416025c1184071948a01c452040399b1201cc5248a2f0d763adc6ee811d16a2184c7038a411986123465681e30b0e395c3608acd175227746cb83cd007101ce52283750b4201cc1678433076d01ce6e48e8d009209641278d750fde293c72b89071b2e195c6d68e071b9213946f48dff125a18445e68b9d088239f41e6849300e500e648086ae805303645ec82bb099e033c00580e117da1aec1a78163197623c4017870b043e32dc39c871518be06242f284c30e3a1c6c073804901ca096c12a824f148611440548a43147e0394024825b04aa093c0d6817d034600e403f89f500522482054ca41148628fc0d88c73176a292451789fb108e3a3449b8071148a371c6618e071b1629245178eb70c2632b40f186c113ba2b346bf8d970f3a24041a1841080e3114451f8bb5126e0dd406085a10b9616342cc83eb0e56031416c82ef05e601fc0d1895d0a22182c21481af00e20ce4235402f81b22f6415d84cf019e002c0708bed0d760d3c0b18cbb11e2039c02480e5176a29245178eb7108e3a346ee893704b6096412a8679049e381c059802f18be) (ReplayFast.packedGroup 6 0x17840358837052a12da035ca3f062a1c0427d89ad148a1a941aa84b7052a140420782bd116e01aa032c0e501ce0bbc17d8a9101d20b4451f8701148a17dc4cc8621026203c41938065052a2b7c249875705061d943af815d1886222c50a863b0e961532032ca45147e2d845a887010a021714059806506aa0bac1bb895305e20b5c31d888881e328fc38084b70c52127a063c42104ce074431582950a02031c2fb89990b8218a431d83b110a5031e197842280d718ec11b40538066141c03084ad147e01dc5228451062a1c640b68a1700a603a44fa82dd06c21e0c16889170bee2b642798999135a12ec2f0835d045a1a94032878680a7285c2288315083d00de2cc82930a4a0cf2019c005062a0364228841f142e09cc3484005862a06dc2e881ff00ee291418a81b700b2141c03084ad147e1bf422887e3000a10f42188033062a06dc2288a17083d00ce49889ad09f613f451786c70a4a192c20f8833106a0b042ec872913c607441398c210dae0f2c40c8115090e025c07883db0a9a00cc1188065016201a2002c315036e11440028a17083d0016063866d00ee291448f84b10a0e01842568a3f0fc607fc18a81b700b20bdc0b78037126226b427d8b1f094628bc273864900a6014400282af02921fe40f081d90dda214c04b8819065a09240358032818f19b403b8a45123e12c42838061095a28fc3f181ff062a06dc02c8931135a13ec58f84fd094628bc27380530a4a014415781e10f2607641688853012e10bc21c82c70a1e30841778819022a09ac2bd820c80d70194091406188ee11e44fa8315041e143c423803700ee29145af827500c228fc15987e3135a247c17b805908ea24dc1a981d100d601dc23b847913ea083c2878847062a24dc23a8059006e0acc1a981d1000a031c138406b894612c421e843113b209cc1498819018e308416c851900d60da41d78142896319b456c435385822912159c47708f227d4107850f05662a9c0fd42b388ee11e44fa820f0a1e2d7c3154061851e0184315427588ee11e44fa83150ba1083e18a847708f227d42e8831508ee11e44fa8451083e03d448f809708ee11e44fa8a1704ce17dc2e0406b8dfa0c544d681ff08ee11e44fa8059126e114428c89990aca28bc4c783530a9a20cc03586750b85076615c89cd05660764444407780ee2bc4228831508f227d432d4077862a2bc403b820f16be160c228865b005227d408a8251096d01de5788451062a01dc23c89f50cb501de4cc8bf903fe141c2568a3f0b5e01dc3ea831506b617dc25880e9053e19fc31c87010a962b0413a86fe8963114418a865a895b0c542948872894b137c40b44a3947e1f8c37e850084bb0a543f1825c893f0a5428043e98b2e0e2c1f441ff9492165c0ff403782de00da24ec1eb1565126e1d48b1d0759124e13284c90c551216283867c883b0c6447f42bb857604a425c8c1103010f762038c6107ba1b0420e407d886e01f223dcbed0d76179a052c12903610076228801d05b202921a9ca4305b20d4a235c14d0e81119e2c18c0688b323cc372855288af06dc134444f90521d7a222c3c9094111064ba8796883b330411a441994a6308435044179482330c3608ccb107101ae13981d10f8a1eb4126806a8827064c63d84b90442317c36f421191d2084210fc3c5079223c4250821e8123024452141218f1a04821a7c193069d10466d784e4880b36bc30d43439b5e0d0a200cdad0c350616566818487f72b346cc43f3949e06121f8ca4f1b310f766718a5c87a7100465c43cf880232ea005c4010015033e0678cb88793033c65d43c5819e002a036c06d0cc50ece0368692875b01b465b42bb857618620a3c2bb099d050e51f814302ea051c4d681c8842728fc4d6821284eb065c13a42af8e0a0aba15fcbad057d0db6600860686d724ec1d64077862a2c0a00fc01f00ed074e0e989be83e311fc0f84145828a0daa181c0110605069641981a4867320bc30642758ebe1b8c39b421191e20842117c277045d087e0c786268423087c31341b39482330c36088f682c320ec0b040b3816628fa0c9c1b3099d0586304853e8187290466186c1018504d60b089fc822f161c2b9865c817f056c1a3841f05f627d40a18429123e20f4523850709f6014416883a7017e207c0c98a41022e0fac2d38ae30efe2e4c5e2411784e224ec37586db023e056c4d68a4104ea074425b80650c1e2b7c1368293148608b43ac82dd0b121464275811707d62cc45b58211026a101213ac62d14820a5425b4105820a0ce45a88b61148209d451f412b947e1c3c0954339820a27a445b88b5076629041e2836d09e228fc09583391346290a1e2ca410766041445a88b706da0c643258a4309e204aa1d9c07f020904ae51f87e302010416082814d0e822902082c3b3116e22d451f83c5020a0d1c52081eb0d160a540804105878a0ecc17d88af071e290c22889a3062a039407389f50852122416e8a41062a11440f5845907d614cc082812b026a14221e2c9e9116e22d451f834711cd0ece1d98a40877309c42e343b792121bfa1d9c3b316c22d421d9ca3f029a1d021d8c6eb188a28fa1d6c6eb07f506ee51f85a30dd61d640dd89808503213c140439b826229921ccc0fb12890e060af899e83d30eec17840fb81f612aa051c1d71555021e04380a30702))) (q (q (ReplayFast.packedGroup 6 0x14e0a38052879f0f3c250441d826629040a6874088270d1c4734045808a2d32208cd891aea31b415e8406881f015415e43ad9d0a397c1898e71092e3a043df80ae875325c41d483271cfa39fc24b84e3075a02ba203cd7d054a0acc1d743ef979a37945ba8e5f06b616143d283ee880b11843ed44039d1a1e92200ce850f7d04f609e844b18050fc63f786bc875b0c6c1f041ef925e19c41d7401b9bca006c59a40d3863a07bc06943a992e20eb21b4ce5f06d20d4c2c2832707510fbe05784970aea0f964b8835509aa39aa1f0cb750f4a397c2c243cb94e216121e2ce5f06a50ece6c48a430fde241a155cd7505550ec653783af8c222f344b58c7f075b0c9c74283a9892e1e940574387919e3a0a1b4c4c512dd0d6e2628e7686ab2e744b74353973a39da1a7cdeb1c010d0e6f48942867b37a4700433791d223da196c3c511e1002e00588f0864f3adc46843139d6e2352057ceb7015d04be09780b684d72b1451f40bd951602f206ecb9b04d5003e00780dc861323bc22c407f80fe291a091c5070245008e380853a803b008c00e42f785de150a107c37d041d01b6177806c83a711cc0e941f182aa07c2079c0f304cd0bbe15d83ac85b326ac59342c580320b12094c34f0251037e28980de857b35d415e42d7877a197a155cd7d016e374207bc4a90d8a03da09cc1b7134502167358ddd0272231c28a8e5f1ce216143d28575092e02143298e81020639f473f82ab09b906ce00581b2858b006c13742c19aea290c6c487ef0db10af66be80b6855f0abc52142b39bba238401b8de8854b37744a1892d1bd21a246e3820c806f100401b840484b31cb412c82a4855f15bc22f82f4855725a4271840a854b1b943b7429d88aa2f6a133cd89148613a41334275814e0fdc5cd426b94860f9c2da40bd8b1e14b423080bc84b7114421340559afe364c02a417799b2096c66b402180460084035401b82ee061c60d40198032006c03542678fde1b32128cd750cbe1e9c202406f80de1452124c58b0acd088e2378222848f292450e8a5e846f114418a865a826704cc520422d880e03a2099ca47005213c2052cc7b014901d673e8133079a124403a405b83d6016a075ccc301d62902112c8111356255c14e83e080b70a3c02d826884470dfc2b885948443244c44b886e817f291445780be841f0c2c16240f389d203ca106cd7d029103ae1d480ea83b30c5420e41cd88fa0e1a0afca9314cd05261fd804c827724dc0a984f71305048e4cd85b6821f0bbc0af866081ff266c283872280e331c451f8bed17b21aec2f3807081fb290466186c1027503de36186650d960a5a079c6cd16761042078c6c110e103ae66580e98d82318206fc2cf066d031e02a865e817f03ac52240b39afa0fc204cc3790de101f603e8a4480ff141c46940778d760eca038cbed111a126a037cddd027101ae4e088cc80cb1af401b834280a70aec1108c5e809f31c4209404d8d9a104401bc7491b2500ce1388070804b056c1388268800b0c542288033036e196c0ff8033036e0c545228059000a24c40ad8507023a108401b81d103f209c4134817b0cda17ec0268389071a013c012866101e60e0410b8818804b014c0ff8033036e0c545228059006e07e40028931009e197450e85cb0a0e07440ad827104d204740bd8b6b009a0e341c484f1147e1084228821704321bb41c082d9004a0f9420180fd11061aac1aa863b0ff604ac4dc40539032025c33f87b30f5a1232027c3150a0e001401981f903a2056c0db827104d204740bd8b6b009a0e341c485fb0cda108402c84510b0e22cc10582170432086c376809701e60e0416c80f70cfe0bdc1f287b30f5a28cc2a4404d836e114420f4037862a00cc0db8451083e07fc4988033036e291418a805907160b02019c15b006609c43484033800a056c0e8826d0e5e07fc498846d006e141c228831501ce03a4072895f108e28fc4d684fd00662bc41ba80df07020bec08781130262014c0278131048e088c1128b6b01fe1684026404f84ca0a0c13c81a7009e16343838a52809f013c00c835b16c228840328a1d054e253455782f080cb0774175895300de16fa027c0ff143a2c144a682eb07de029c02740538226160c128868a809f25f42df404d943a0c241f74033800a1cbc0ad80e501ce141c18a884709f6291402882d109fa257c51f89ad01d2074413681ff126211b4228835b16c201341688a45147e282c32284810626146c45b838f116a00ca026c1f90f6e1a2c138811d052a05ec5b585fb0662013453984bb009e0734029806100d601dc45a8b5113c2019203bca45147e2d0415b86f710fd01ae51f89ad00d60e3c2ae82ab12da21b2035ca3f16c201ac51f8175017e1c4450e81ba80d70bc45a8854b013225b42ae4065868e06ea030ca45116e1bba029c587116620fc3a3403396a2107c03f815b068e24ec37586db135a02fc3908a410e820a9425b4005800a014c0198077148a1acc48b870315b203a413340058066141c030805300ee291418a84fb00a20b442568a3f0e022c7c4d681ff1262001422880c700ee291448b850700c212b40198a3f000a014c03b8a45062a13ec0288b1f135a07fc498845100ca141c030805300ee291418a84fb00a20b442568a3f0e0226b40ff800508a2000416e83890f0617dc4cc8b610976) (ReplayFast.packedGroup 6 0x123c5f6400f8086003c746801f1b8e02145f6812718be2f640a38cad019e1284676818f148e04741388e071cae08441d986570072290403b81d10096144c5bc8a3f1486183c4da802505f203941c68691147a1f6438c829508c2084c31641ab888e2e0a093ca3f0caa290a05bca47195a290407e81d10476205c1b783710042006437682a90afe03540934085891e2902025cd7f1b12364c0638dd104ce35d438481788087291c08e82711c0e003c7468e5717b2051c65680cf00a633b410884a1031e0ecc00f8dc70cae00e46c48cb518e228fc73586bb1482123c5f680430bce377403684e904ce0d0c308804b1486195451f404b98be01dc6bf80b705662f3463f8971010a1c242898b791c0e37745ec8147195a033c0298ced042212840c783b30cae28fc65a848f17da1aec63885e700da099c1a181d11486183c7358271007237446f2834f02fa11941c5809d05f2012c3488a3d0fb21c6414a8461027e1d420bec611179a31fc4b883af064e39f473f849709c625a4057840b07c105e626a88cb069e2f342ad808d100a10ba046cddd054a231c30888bf06d1009e40b8084801f291c01c8a43147e26d4013860f02b609c4283811d148212dc14a8143011a0474283827102b628fc07280e7108e19bc380800f114a18ec39283d0811b207c0bd85fb00aa290c307866f136a245c4168b61077629cc17882af0c7628e202aca3f0dd22fea007ca3f0c1e039c4da85c50efa04c4000800f13e9009e52081d1007500965ef82be803f32b45ec8053196a33b40a380cf0942063c10883b3004a009c7358e07011a039407380e1147e010c6388bed0d76179c344817d04e2291c2c18a431482074400f80391d1a317c03681ab0b3a144c16789e71bba362427483f1125a19bc72b89b5122e01dc02a8d7f05660ebc0bc83cd14e600cc38c84ae8357395c6ee86891b12051c65680cf094233b40c784e904220ecc52183f1125a1844523858318e235d415e8d7d05662f3463f89711482074404e801f08220c9c1e6849712ee02bc26f87a50e1213642c2417d947e1954521408d9c0e009c7358a470b0600947468bd902fa317c31e81ab148e09c401c808d0756251c52041ab97da1aec0d584330ba225e418581fa835736240a38cad019e014c2508ced031e28fc65a8c71030201b427482110766290c1f88a470b0618f472b89b51aea0af441684230d4635f415984071bba0a945e684a71cfa39fc3448c7f12ce13844b88add064e137c24b87090355010e4988a4306d6287411280430cd20d320d5c0af1ba60f2c3d2417d804a28fc32a8a42804f291c26a85831cae28fc52180251d1a2f640a38cad019e014c67682110942063c1d98d89196a31c4703802718be275c0c08d750fde31b435e817d01c22fb435d86a300da377415282bd1afa1a242ad861105662f341aa8327092e02bc3d28e8506a6397c5ba8de51ba601dc384417d9486291c2c1882d04e228fc4da8a41055210c4348894708e20b2438c84ed03f9009e51f8a430caa00965218025147e26ec307802682f339f461684950472236a013ca4701de0dd4186843301ca039c16a884716fa045428182eb0b7500965218a3f148200e401385f70c1e291c2c181d1122e26ec4cc8701105a2b043c3887b02b609c401286ff0cde093a013ca47004e21ec21841038c9e1acc0be407794821b046618cad17b201dc54f40e983aa07ea036ca4101d208b458e806c81bf28fc4a78a42813f39841ad85850f4a04942ba8103092e156c057408d86ea0a7203ac6b30be9010e521860f126226d41b58a1d102224941a6887d06a20f7c37f403b84e2113201cca45042e00e452481df148e039407381aa8073085c5238029042e37246568bd9028e033c2508a3f19da08440c783b30cae00e40468a45148e160c4eb8e6b0a2604742ce809f004e3a3431e827118be395c6e48cad17b2381c070843317da1aec03680e904ce1a8c6ee868906ea0d0c53783af00ea00cc021802b02f200ec06f408d948628fc10b80390caa290c3078a450866039c0728a470a0a0c3442387cd136a04544fa852b041e0b544c34039842e290c51f831f042e2914523858301ca039c4238039042e28fc07380e5148e291452189b50e0221ec5468381011a245201cc507023a21ec0ad827109562a341c082cd00710c7e746865518be2f645228a470b0618f46768dc9195a381c07080e717da1aec03680e9057a374418f8bb5098e290218fcdc917b2051c65680cf094233b40c782c104220ecc32b8e57148e291418f8ddd0d120d0c53784a707dd03a60748a40804f291c2c18507023a21ec0ad82710c7a00cc0bd8027108e31ac54684ab102a2ea45cc431f8d4628fa046c131052a023210bca45148e29041be887b004b28fc52189bb0b060744138863d05521fc4012821b0432085c1c0860f063e0dd432d85d108c20e741f385ba8863160c0e8863d03f510be4978b750c220da21beca45148e29041be81d10b0615821bec1d1148620b451f89b5148a291c2c18655023a09c431e82a90fe22ea41be8715145e208c091832b05920b34217437d948609c4523811d03a220b44da8a450b061a4451e81fb0e322d9c10d821905920df425587690c1e00ac06e839d0ba110be5d68944884f1a240f74423948e077c1dc81fb0e3205645b382c90829)) (q (ReplayFast.packedGroup 6 0x9e51f86dd04b20f62003c007148e29242b9838b0c2a2902003c0071481004e36683b0800f009c0538ced0d76001c746800f195a2f640298cb518e228fc0e880130ece01ac0078bd9028e32b406780a719da084400384a1031e09546c584e9005e3a3435d802700260744638842b17da179c6c584e9147e1c043b38a470ab613546768e071bba3a3472b8cad01fa2c3c6bf88e7056600dc58b8bcd068613fc1aa89ad064e125c05787a51d0a0d4c72f806d0b060f5404f863d005901b60e88ced1c0e291c5228dc700da37446ba8de517be2dd46f88df31212243c2808295147a021425b406d98da35f401b8e071cae291c5228dc71ba237940bc8b7501c202da016c0e7057d004e0e886c1148e156c26a82e9028e32b4067805319da0844250818f04aa11447038d8b1bba395c65a8c71147e317c08e8271085606040098bed1aea01b46368d7d005e364c152812f0c220acc01b8bcd06aa0c9c24b80af0f4a3a141a98e5f005a29146e38dd11bca05e45ba8df11be61024223890f17060a8c252402d84e204742cd84510b060f5437c863d018225945d6802c81c310240d54027804e2902035c3dd0bce10ac5f6402f8d7a01941b28b38804f2f6405380070d763a340078027147e291c4d6816f0ece362c0a38cad019e014c2508ced031e1b0465a8cc31996318427481d1042209546ee8c7104e210ac5f685e701fa2c3c6bf803700ca0d0c73582b31c0e2f3427f8e5718fe25c44d684511bba3a345238327092e02bc3d285851cbe020418c814918b9009e6c58bd9028e32b40678053094233b40c786c1196a330c6658c6109d20744735821104aa003c2288e071bba395c5238c5f023a09c42158bed00ee2c3c6bf82b3006e01945e6834309fe31fc4b880e10ae60e2c2cb8aab005e2ea423e847f00d627d43ec80e91aea29146e3802682fb205c5fc8d748127395c5238e6b179a31fc27f8971064e125c05787a50b0a397c0be809316e905be0e8838b0b2e2aac23e847f13ea192c18c80808293381c52381231b8e0dd44a383ab085103867358147019e014c250818f196a332c63084e90566377401b8343179a13fc72b8c7f12e2291c6388a3f02de0c9c73e8e7f092e13844b380af15ba1e9445c85851ba6397c6f288bf02fa0ffa053ca2f147e1c54473409f88a2196c18c8658800f291c0038a490ae60e2c30a8a40800f003c2288e07147e26d46ee8e8d1cae291c6568bd900a632d40a380cf09420cb4638809f000e290204fca451b921a242c1837517f235d432a882d0c3a317c08e8181013e291c1ba80a70e2a28bc473409f97da1aec138863d01c233b40c7806d07e635f41068657068629bc3088bcd013e13542ad8355064e125c05787a51d0a0d4c72f8b751bca374403b865e813f381c3448ddd17f235d40a38cad019e014c2508a3f148e26d42288375105a195408e82710b0618f40708ced031e32d46388c5f030201b41068a6f179a395c196861d07e6195c1a186111afa3a347358a4118fe1b040e8801d154625c44bb84df0cbe37446f28b75013e13744638cc307ad03862c18715145e06dc195841f14b20b2418b8a93074a2a3440440a78b0618f4070845b17e20c440ed81fa80272f7c0df82bf0026042201ccb6106ee0bc2003ccc3147e19545ec8147195a033c02984a1148e0524003803919da063c10886c1196a332c630818517da1aec0d68a9f1afe0fec032859b03a2381c7468e57001e31c462f827100e6039407389fb057e00941ea895906c20b0c6ba865f04a2371c0538b8307ae06620eac0e501ce00920cccdd102f105265238039091d001e0078451148e290400385730716066c23e847f13ea107c1a480671525001e0cc8cc314821aec5f68a47001e2f6401c8ced1d1a28fc32a86c108a2381c44e8a47195a317c13880071b8e0dd44a383a307560fac1a48428800f051c06780530942063c1088cb5199631840c281ad153e35fc1fd80651cd6377472b8a4718e228fc0a48343024602d4003897712ea2ad4543840b03d1048e7358ddd1cae07545234073947e183c22889b5147a1a4414a815502b20f6c20f8a9307762d8417c81c8807328fc3078931136a003c0db8715145e01cc08c854503c604ac01c80590245066600780e10332192c1c5834910ea29020ccca41091e24c451f89b50e2a28bc0398a4103a21f8c0cc420f847e2baa007c00f148e290452481df06f507a613783b08097283402541d5856637446f2817c8353103c6e8416f9bba0acc1a183ae8073172c2cb872a801f291c5208a430072003c51f8a2f126206a42e5859702de1caa0d4ca43001e04ac4988a3f0e2a28bc01c81d5116a22dc5a8835f0fa604740d441d5947e290c007812b007226d438a81e30c1e15140b78122835309c42f4412388a624c4098866d148228bc38a89b516a61c4c39481d1050627e408e81230416025c0d487d304621cfc3bc846304a61eda0d4c7130cda07e40ad872b0f6e121450a877508c617ec0d4891114e5066651f872b033204c4307862c82df1e443c983bb1371049e17a86ad0c9e19bc5db85d4810b03945d6404b947e26ec2d181e8808705bc073862a803f1fb45ba400f99da32b45ec8053196a31c451f86bb001e007c35d8a3f19da32b45ec8053196a31c43b383dd0bce2fb42478a40803f317c0c08a4100da) (ReplayFast.packedGroup 6 0x4947408e711cbe01bc062870883a7026402d800700fe29040e9859718de291a0e9c5970716290c473818d0e22291c0e989b7137a11f44fa80e883a729143228917020a282c1dd82b90de6218417f41bf854e290c4168b610a2e202c2d341b7948e15cc1ac419d94862494307893d0886067409341ab948a245c05f407f8132016c5218007147e29040d5825701ce03942448a47093a01fa0d5c169147d01fe5228917020a296c03f4169905a0a3c4b08169096503fe1478a450c8a245c0828a0b05721bfc11586b68133291c0ff8a4080b7016c04c8a41148e04cc51f8715000a239a04cca4706f6290202dc00700b629040d58a470b2e282c08289170c8a03fc04c824081ff0e2c02d8a41148e165c07f81cd137a27d4325839314b103fe520805b000e06ac0828a47122e0e2c2cb876d14b61fec07f80e501ce27b207fc931148e28f40c5864b051e0c5c51f883101fe0be420a41ad85d20b7c03382bf12ca039c32541ab948207fc5234031823e00c20d2cccb02d5016e520805b148a2acc523419b8ad209220ccc66f0cda095a0c6c82d189d016e522837900b6291c0e68a410b2e26f44fa80e880b729141bf8577031a016c520418d947e2f245ff40c797b2031c35d83bc80b70534138805a8303232c494417d8d1219c20bcc689125d01de6f2834f081a01da08dc99905b1041e37f8963020d027e2b9809f023505be36e892d0025053e16384770439052663f83ac8027395c3328c1b002504be29c82f080870a3c0214107820e1bfa08ac11503b621da07ec3d508a22a4c4fa865a81ef395c2178a46819f245c16d88c91471030657889f5046d02de344892f0125029e18a865a800f001c5238a41010a11aa04fc55911fa0e441cb89f50b99027651c82f4813729141ba858311360b2c1794085805213c203bcc7f1d0a22fc04d40199bca006459a406d9b16290c5228dc900d901ce0f081d70e3d013618487548063245c32086b30d29003e5b0843e800f003c5238007000a2902017c7e50fba1fb2012ca030cf5001e5208a47000e29240eb837a8043152c0404007995a2f640298cb51986332c52086c1000e31846768a2f147e1c544734007801e28fc4d68007004a29040b78a46800f003c6568bd900a632d40a380cf0942105c19684c3030a009451f86551b1613a4017803119da1d9c52080071d1a31c403980fd1afe2c3c01b809d147e1d9c65680fd1482291c007802100ee37446e3804c80ef291c26a8e571c0e001c402892f0c2228fc32a8a4103a21d9c746800f0ce207bc5e6845106aa24c44d683270cb2125c18c80af0f4a3a141a98e5f16ea027c2288a4105d2362c52380b71aea144c03b8084813f232c6e383d506ea027c21489f5075604540e9824b1879008600388af147e19546c58701001e24c450e88e7078e28a40538dd11ba6371c0108bf91ae9008652385831482205c01080190dda0aa2053ca3f135a196418c8e6b1cae381c0038805125e184448b85f714823a34523800f0ce207bc5e68e7d1cfe03dc63f84ef09c60ea43cb8451014e39fc73e89670bee21044228bf905ca19943af86010c45029e6ba88171196371c1ba8429107a0eac4458283128d02765228dc91ba201b44988a3f135a291c00783d5148228fc04f80e501ce0afa036ce071cae291c7358931135a109c73e8e7f09de138c3cb831b125e1844036817d119502160ea85d080ef0cbc194814f06b901b61a78bcd1cae291c735806d084d01ce035848e80db39f463f84ef075100c65178a3f004a1c04473402d91d62532012c06d17b2317c6768a41091e2fb403b8d7f195a014c65a8147019e128420b83fb001e0cb42618185005e00c45238451005a2f6462f806d19da29042478bed00ee35fc6568053196a051c06784a1082e0fec523811d04e2003c19684c3030a00bc0188451004a094432f8d751c0e001c7468e5700e6114413885830c7a0dd44a383ab12ca10a2039cdc71ba205e451f8c7117b2317c6768a41091e2fb403b86bb04e207443608cc3001e32b41eb8975156a2a1c3cb88171b1601cc416860f124a060c33788950d5900b652285830c7a0f5401680a6809b09c40e885830c7a0f5401680c0804b06fc04280e5004900c651f89ad000e28744988c5f19da29042478bed00ee09c40e88e07148e00c41388e07148e0474520800f060a2fe40df8a451b8e013404e8007115e20140078a3f135a28744988bd917da1aec52086c119863a3465681a5025e0dac40885cf105a089449281490eb6224c0f287450f0904be4978e6b18be395c5238c71147e362c3868dd103de19c473e8e7f0126259c2708261119500c66ba865f04a22d840978573071622b40cd823d08fe11f44fa8431077207ec51e8a450e320be414a8031037610fa097cbd918be01dc35d8a410d82330c7468cad030239ac51f8c7117b2317c03b86bb148e047452086c11986001c7468e57195a20140978dc70b062284495823d006230b405584bf03dd06065228dc90d1204be7358e57148e374409782c503dd027632580e5013905264d68811105a0b6442c8892825f24bc7358c5f1cae291c6388a3f0f4e02d46e881ef0ce239f473f809312ce13843b888ca818304744a3818d07562962053c5830c7a259432d408597be1f640df838d057d01b651f8715145e239a035cbd908f5)))) (q (q (ReplayFast.packedGroup 6 0x3945b086bb14922f6404980350f1a1e3c1758038812703943378b611aea35f41fd801d06ea1aec7038ced14922f6448b8a0b06ae2b8c62f803505d60b744fa82fb16a200e442d873f0b96199413a840717060b5a03bca4101c6114432d831101d1000e6ee892d1aea35f41fd8e6b0d76395c7038bd9041a29bc1d780931cfa39fc6f284e312d2259c6e8800315ba197c3ea8076806b317c6ba8d7d07f600741ba84511c0e33b452483eb01520fdc1fa839f07422e0c21483bd15260ccc17d840716a21e0401a80d481c7016c5248a470026290402b8ced1aea2f640a380d700a60f2419685dd085601c439c818f07e631c45f684511c0e29146e38645122e282c32b8cc3199605ac0408e8d062a056c2838b610a3600ec33780e701ca211c27d805105a2296c3998061071e22d45a885a7068e0bec37586db13ea047c16e8695076e0faa040cd751afa0fec1528a4506ae317c6e38e6b0d76395c5ec80e3024639f473f80810cbd015e22882e916c2042c0638a450c8a245c505851b01fa19bc07380e513ea2b8c1ed89fb0a1600041b083eb01620b44451873300ae169c5c940fd82160ba422880fd02b20424188848a81fb09c434840e39aea0a946be83fb080e0ebc32f86bb1bba35d45ec8a451b8e0d5c1068c5f14de038607083bc81af11ac5204013947e11ac520400380ea377470380d70d120dd400980030be61ad457185a10d0e247c57940d7948a371c3228917147205ba063c3d513ea0dd422882e901fa040452c409b92ee25d404d40b5816a110406340d581aa038a04fc96b18ba0522043c46b18e101de62f83bc80b7290403b805b145e0dec523408189c2259c455407f948626ac1574077948201dc0fc8a4680ef01fc02d8a29010229044ef89e513d227540038a4700ee05340a98a9902aa28fc1ca8087044626b404f4087829a28fc5b0815902a629143b682d10ff6169c17c8bad176a165c1b08a43136a074c5934077800e016c03f89e51482020452389df00ee0dfc111808706fe132c07380e50b2e2eca043ca3f16c226b43748955129a0a8404881770b2e09f452189bd08fa183c4fa825d0ea501de0408187032e001c02d807f13aa27ac4f28a410856291c33286bb17da381c74689df13d233b46ba8bd9028e29146e3876d0c8a0d5c72b87fb15ca317c15d82ef07921ce4196861d031e0fcc32b846b147e31c45438b61096a169c6be820d054e223c1fd8ddd054a330c0588611077a197c1598dd100ee0e2c2cb8451067e0f8c17589ad010d01de3848bcd118e0d5403b855b1cd5027e37480d709ad0246153880f0b4d021e374894c8103291c04081f9148102060488a4108560494523807f000e0244520805b054e28a44ef89e913aa027c0a68a9902b2055451f839516c20134111808101ca27d45da8a9300020b2447c82f08103001c03f805b13d20244520842b054e027c0a68a3f16c2291c4ea8a29009a088c4d680990ae2055454c839517b2014c03881530d762fb4703830113be27944f58ced147a073c52c829505260a24216869b01020bc4375854f037625543ac811f05fa18fc359864f05da062c2fe8b67010e178c2fd85c10fa21e6c1144125948620b40ce846b147d021e0e281c11095020672b814d147e26b47358d75028e014c1e4832d0bba1ce40c783f318e2054c74680011066200c5c7880f175a17f40408b671b92330c5778087109e317c32b8ccb1b42060c0b58d8b1afa08346c98179016a18446e8896b02fa2f3463f8e85024a3a047388e5f0302205c1de8c8512ee25d40b8884a809b053451f8153060229140d5809d0c8a245c2f986010cde2b942e08a3d0fa20a544d9804c813f291c03f80070122290402d82a713be27944f489d5013e2d841dc866f01ce03945da809d04460dfc4d680ff05e20bec34c89f51526230a07fc001101e27d41cd894c813b190c04e409f84da28fc265828f0d6e07b407f809f01ce039413c83850e862a4c5da8bb305921c1c4e382e1033616440d78a5304d6068c286851f068204c42a884db12a1040628780ad073a1fda048c07f00b60e2c52085971452277c4f289eb13d227540038a4701220e2c2cb845102ee29143b68645122e1ff43fd82d10dfe06b408080ff02a605640aa8a3f135a06dc34282ff107a1a64188832482031db452287fb122e05a451f8129013a0f0c53989ad03990246521882d03ae05340a98159147e04fc4da8b2703a62ecc17c80e5012228f414a810083af290c1c5859702d228fc4da81d704fa26f423e89f501d1075e522876d0252245c3fd809d0786073453941d39322290c4168301148a1db43228917036e213c57285c115aa0a2c4bf87d1068a0fb20e6c347036f210c43085fc82ef11441c58597137a07344fa8a590c962a4c28780ad073a0fa20b4c38b0b2e132c07f80e701ca2eca04eca450eda191448b87fd013904a633783b880eb18fc03a40d795be08544aa4099886a09e4288407f948e07fc520405b80fe026402d80d7148e07e4520407f80b628fc5208085148d016e5208597148e31bc02d8d8914861fbc6768d7517b2051c52083830d762fb403f81d3150e04a41e4832d0bba241c0db8197030e199404c81770d4639ac74685b902d2317c72b8c7100e20bdc25a87391c0e20e46be82bd18da019415982a5094e2f344b58c7f1d0a) (q (ReplayFast.packedGroup 6 0x2672001c0070006016c5248673147e000c09940218fc60ce430783bb0095000e0018006803b114403d40038006016c4988a488027330c5ec8bed05de0692007c0eb0c6d000e0078003148620b4009805b1492290421581bf0339003e0078ddd0026000c52189b5105a016c52483010fde362472b8e07148e33b46ba8bd9028e1aec3078a4108562fb400e8a41001e291c283815b0026000c02d8a49025a008416989f500750086521860f16c2056c4168a450c8a245c50583bb0a3600ec33780e7174a27d451c83db09060b4452d806116a2169c1a3854f006201fa00ece6b08d631c4029807100d60f2439c832d0c3a063c4838c6d0d7a0074344892d0c220084521860f16c2056c4da882d00b629241808a0b0776307c01d866f00461ba42d388b70a5e2a0414d87570ed60652011ca43105a033c02d8a4900fe00e461280748043372401082c10bee1d9c3808999004629bc07589b1044228a45e682bd052e027a010cdc90d1210ac5f68ddd148626d44168e571c0e33b46ba8c5f00ae35f415e82b3179a31fc4b88c5d1cbe16147388313092e02bc3df8e81070e39f473f84dd09c2072c4638add0e12330c1de401d9aea36246368c710d76291c283815b1bba33b402d8bd9148a371c01d8645122e0d5c1608cc30cde28e462f8057068635f415e8611056637445e68de518fe0074037802116e900764b88e5f0b0a39c41898497015e1efc740803304dd003e0018a430fde36246768d7517b2051c009805b1492195462f82bb07920cb42ee89071d1a37744da882d1cae381c52386bb005a39ac520842b17da0bbc39c818f18da1af4007846b18e2015c6be82bd08220acc01b8e7d1cfe02dc27081cb1bca2b746e980c50e11003e0018a430fde36246768d7517b2051c009805b1492195462f82bb07920cb42ee89070d7600b4520842b17da0bbc39c818f18da1af4735860f1d1a26d44168e571c0e291c5228dc70582003c73e8e7f12d20074638805719860202016c0130d76000c52187ef1b1233b46ba8bd9028e016c524865518be0aec1e4832d0bba241c7468ddd1c0e291c26a8a4108562fb41778739031e31b435e802d0d1200d463880571afa0af41598037179a03dc6f28dd11ba63724384804d150e330c1de405798be0bbc25a87a903123182026ca47006a0dd42cd810b1486183c5b089b5105a016c52483bb183e00e414a8a3d0cde27d4067836705c6106c1f1807f07d602c435980750e7e204c3cd8347184d00e652183bb183e20b40a181c916a21d6c1e180cf055d00d604c859b021605340fb84cb01ce03944fa89fb06ce0b8c20d829903ba1474266805c805b33b4001801300b629042158bed148e1354703846b17b2051c5218a490caa317c15d83c90d760bbc39c818f1b8e0b043f78d891aea0cb42ee890718da1af47468ddd1cae31c46618ccb02d635f415e82b31ba22f346f2808d01ee00860708708803b245c0a686b709960a0c33789f715c60aba007ca430fde36246768d75028e292432a8c5f05760f2419685dd120e0bbc39c818f18da1af46ee83431d1a381c1d7841114de10242238b8308d631c425a400380b629240018a4108560a9c0098a4716c20074007823708da287418a815b135a141c07380e5108e13ec07f82f1068e0bec37581210a4227d42958ab105c1003e02d801300062904215801d16c2292415386bb17da291c6768d7517b2051c01a8a1d135a015c0108c5f05760bbc1e4802d0e722bec3c68c1f00c6063c2a5800f1986051440786ff1b92332c4a6816b1afa083401c814d0e9a1d3c265866f147500e6638804d0cde00e2026cdc91aea2f640a38a49054e008462f82bb07920cb42ee86bb17da0bbc39c818f07e6195c4d68e8d009a1d144c481b710ba0a7a016c05b1492004c00182a70042317c0164021935a008202bc9ad143a1ba4048894c805b000c01a805b048e37246768bd9028e004c520842b0576087c6ba8445031e0fcc32b8cc30d762fb41778ccb02d608346be89ad149228747358e8d003a0c0472b8e07148e00b42358a40805b31c401c866f009a1f843f5805715be321c55a8a8702ba1cf4016812680af0ef432f8dd1084e01b414b882d112e060a026cdc91cd61aec5f68e571c0e29245ec80c900ae1aec5f68d7517b20ccc1de8a87016a364c6c5882d0206013202bcdd1084e1994137810312ee0ef4036404d8ade060a01cc4511482196c18880e8806b291c02d801300062904215801d0216031a010c5af004100765b08a49054e29143228917141622bc28d882b16c6157c42d8ae5145205d446c88df0b4e02fc04e86ff009a1804337825d0d4d000e0718375148e026402d8a490026290402b8451135a000c746831502b6141c05380c115e21c1c13680e701ca044c23c838109f616fc27e81310a4a069c529852307d5000e6768d7517b2051c06b805307920cb42ee8a41085601c439c818f07e631c40098cc3199605ac6be83fb00ca038c00e83750d12016c5248a4700ae2fb42288035062a056c28380c1085220f423c800309f637241d38050806b004c02d8a49148e290402b8ced1aea2f640a380d700a60f2419685dd085601c439c818f07e631c46618ccb02d635f41fd806501c600741ba8689013239ac5f684511cae01dc33780e50006372401a826d02aa0ad45d6403586ae) (ReplayFast.packedGroup 6 0x56c0bd830d1482074401d80e5007e0cc410e40298012056c001830d0c8a1f1c01484210bd901360b087010c1e26ec5248a0b0c8a1f5400480390aba16f402b807f03c2264c4cb89230c5e1afc4d881990be900de0b087d5000600241868a491416191433780e701ca01a4423801f025e087201ac00300120c3400680ef01ce002400182cf108e0872012c57d0801002e1e9800a8027291c00481f9148100260038009026628fc3398a4103fe291a004c009148211aa004ca3f00261c04520800900062fe401b811b1485004e0048a41147e004c0018bf90cde10cc2e888a909f21184334866b0101004e009800900062fe43518a3e802731c40d98bd9028e014c2228ced031e000c0048bf900b61a246ee80251b9212641ba84331c0e317c520829d0d76004c133802d179a13fc523805500da00d46f28b75009901b635d8bed18be31c46618a4117b2026c1de405580062fe45218a3f08660dd414e860f00ca07ac2cb89af137a2ecc23e89f505f222a4416807508c204441074025800600245fc8a43147e26b43078055149201b401288c1116a0d1c03b402580da009402a8a49144a28a45208a47122e2924001800917f2290c51f860f0c8a00dc4d6807100f2000c2898bf914860004173880d0fea044423088a901ca07544fa8bad02261a5437f81070dd20ab203cc34700ef2d842d3809080e320b4521406d80aa2924505800300120dd45fc8a3f0c8a290401b878f116e216c4478917000602c42e58a430c1e26b4036882d148501b606e80bd07f2214446b405580060024219837500ca2fe45218a3f0c1e29044d681eb0b2e01b45d98a46804b28fc5208037004a000c004843306ea01945fc8a3f1486183c4d68a4103d6165c0368bb3148d00965248039004a22d4209402580722924505800300122fe45218a3f0c1e19144d680250b52024c5238b5d09a61f4c28988310e2e0004173880d0fea044440d88c508c2248c1fe88a9006619fc34189f50bf61bfc089805502fd00e601c8a4880db165c0f5837500060034056879f06320e8c06e4065861e2f4a007c00f1669013672b8062806f24c40ff8a468013002451f8a4108d500d66c481a8801329141ab800880671914019807f0d3a1a5c34140338cd21e3c312401f948a246c48c89111492282c2d78a4302c22d4452080930c1e1c044d686690f1e01c43bd8a81078602c42e58a1505ea17e415b8087100e14f443e83890a5a1a7c18c875d08422f3c03c4009948a245c0198a471482291401b8a49141624c44d686450006007c3f58a2914320024049885508c222d41c788b703c21e343ec83470b4e20c43ad81d5036a135c11386b6803f291401b8a490066007c45a88b716c2169a00fcced17b2317c15d8147088a063c35d8a450c8a00dc5248a0b148200cc2478013150e01b4032821f030a1ba45238e07126226b46e38003110601dc1b286cd003e287446e894d04e200d200fc00306ca29143228037149212046e38ddd00c2007c01b8a49090206845228a0b135a1914001830116c2013404c886510a2146c334829f15021ae40838a1502c61afa00fcd8b048a2cd46f2833d179a13fc1808b610ff621942d38e570b820be400f4077806e29244988a4500ee290c01b8a491482123c04e8669013102766ee8a4317b2051c62f82bb07920cb42228ced031e016c6c48037149212040198a87148e381c52086bb148a19146e380030026099c030806d048a1fbc180809910ca2cd472b82f90cfe3794308801e80ef0a9c123878d069901b65f68cc31482317c6768076806701b4337800314820274182848b006609c4348409d80da19bc3348a45006e292449889ad0006290c04e88b5071e0d1c3ec882d164e216456a409d806e01b43348a43149202664988a45009a0eec1a382d880db291448b8037149229140368003148e2904505864501320c1402c81d5013a292452288b7116a2d842098b6313b61cd434c409d800600dc5248a4500da22dc45a8347135a1bfc257829e813300dc5248a4500da22dc45a8347135a290c30780919486000c571882d095e29cc157406d948a245c0364063878a0f940318497012202ba036c037149212040018a450c8a282c15c86ff10ca0a7a034c2b90371007e00182830fa20264735833d179a31fc1f28063092e02bc034806d06c6007c565409983aa2f7c5d68690812729244988a29143216f201bc03714810246034806d09aa39ac565408d8f0e2b7c41b4037948a0d5c01b408794860adc403887d05160c6416a4037948e165c0f5803700060c141c5864b01ca021a01bca47135a000c521860f0716165c051830308fe00da043c513158627b203fca4300fe0bc2040ca430c1e26b403a8a3d051e04da01bc9f5006d01fe269811080f726d461b407797b2021c1de4075852a1f8c51e40718faa1552037c04f03260292036ce87080501ae742831280d33a1420140659afe0fea031ce8d064d018632b834280bf0e2c069405d810a11aa012c0251491016e26183b280af134c47d400d81ca0032026c00310c61db2025c7610eca113a01cc8b700bd00de52081d104e207ec51e8691015a0e3443382950e3208040344035860a07545ef869100672eb40ac815501ca0072018ca45122e000c197832114b60e3c214400380060744520402d9bba1a245374023903a))) (q (q (ReplayFast.packedGroup 6 0xc16180370676290200ac015002e00d45248007145e000c19d8a40802f00dc52081d10d22034414982a90476082c0b981fd0d4600cc06d80cd027a106200ac2fd002a00d45248007145e291c08e8b830006266c0078033006e0e2401f8a40802b00d45248007145e291c0018043006a29240038b17145e000c06c8015002e0e240af8a43007207445204043806e0cec5204037800603645f78a8d006d00fe08e800301b2070c6438c85038e09cc00081d101a20a4c15484190432086c22480ec807700ec0018007145e2e840e88a40807700d4524402d945e2e7a003c003036228fc00380d9006a292401d878b11cd001e01a8a490096001c52181b1147e1d9c0ad802d007e183c5cf87bb0f221e4c5958a470776011c3ca403f836228fc3b38a470086012c0ad800104e2070c6438c85038e0364134803f1482291c23c815b000209c41b9824d001900fe520823b0526175c4ce803e8087012c0ad800104e2070c6438c85038e0e3c06c8269084a29041498043148d012e0e88a40800f00ec0e18c87190a071c000827101b20c54633800714820a4c5238043823a0a1420c402d800629144ba8977012a010c01685a1086e0ed2021c375148900fe2e88763114d00ee0e88a40807309cc443825f147e1c6401d4035948e00d401c803f01f228fc02e8a40807f07fc520403b936a20b44c440398716000c00080d903be16945238039155622b410d8a408073000c2b981df0c6211f401bc00101122eb201aca4703f22902019c43d04f5003e139800e806303640188ab90fb500c606c825a805b160c523402b8002291403e863505922a32011c0d9000209cc5228095086e0dd43ed8b49005617441e080228057076c404402981e61d243664013805a18dc6ee8012801f266c4cc8b248003107451f801f001e0004400813901f2291c1bd8a40803f003c00080d903e6290406c8b4b001e0e2c0008a59017203d4287400f9482292400080d9083a28fc00f800f02320162007ca49003e003c5228a2f1161007e5fa815506760364000801d0bae2a4a007c029000300041c5800e803328fc36e876f0c09003e5208a43083a28fc0078715136a30dc000859703d6107451f800f0e2a00c400081eb01b2290c416800f083a28fc4da827702b6032c1348295003e00cc20e80d904ee00040078a43105a056c522802b147e1c544da80cb03c604c430781eb04d20a5400c8a0b020a291c230889103e2052c02f80ad00ce022c1f482eb121e2c2a019c37b148d00c61468a2f11cd00ae3b48a3e801f290400080d903d60cec5a5855700620364521800103d62d2c19d8557105a107451f829100ea183c3c58bf5045e26d42fe87ff006627544f581e70056003c20e8769147d003e0078a4708c211f45da80670b5a0bac04b834b0a5900ce51f8a43136a1ffc5fa813b130627c40f340318b2e0a32015c08300562c32000ca4103a20002007ca43147e183c4bf85db050207d2000ca49000228bc06c8a43105a107451f878b148209dc007800101b2107451f878b148620b44da81e3186e01d43078a49145e1e2400f8a45141624c40a1819f0c3e0eec01c836d12920cd200cca451416290c0f18a3f0c1e1e240fa80df0c0619dc3d88b51050e006200fc66d003d003e368815b12c1000606c8a43006220b46ee841d147e1e2c5238a41149226d46c4827718e233b4117842b04c617f45f682950a7a1c9c3078193009e317c14d821f079e1b7c0c783b3006a35d43f789951cae003c20e8a3f01b2290c520878b085626d4416827704c60a54307829b080a020c563897f08d20ac400081430eed003e5228dc7058201840078033094e28a4703876f179a018c5ba81430776379459a863701d61fcc5b0875b183e0bc45a883c2806b290406c8b4b06760f6c20e8a3f0f16292452189b5105a08bc2fe885915aa1f62019ca4912c2290a018c41d0d4628fa014c45101b21f6a00fca430c1e101422e897e8037290c30789bb0bfe04444854019848608cc3d040138026061c00c400f9bba29bc19e8409088e37945c1800e803337746e38a4514de0cf400c80a08027371c10686371b8e2914537833d00361b72006ca470a0e04741cc8746800f09c40ad84570d15000e001800d14862fe4009800706ae2912009c013000600345fc8a428027000c004800d14860c1c0098151148a291c099804b003d004e003800d1486000c5fc8a45002629240068a4308a2290451f800900060c1c33981d102b600ec07380e5148e31340188050801b291c0068009000a290200fc00900060c342828167103e2b0c48a8bef03220394626400d801a28fc520828f03a200240b38003148e001c282810d0266010c132859f0406081423b8322801b001c00f800900060c341ba8433001a01940148a470a0a211c36782070f9900a6004801f02b600d4523401f800e29040e88013149200a42d78a45126219cc0b08b51009a28942358a450026292450580290b5e05845a880930e021f540048003061a19144dd808d006e05b400f842115ca00cc01f4037805226ec380808d148a004c5248a0b0b5e05845a880930012000c1868645148e00dc12e8421007e2b92025c009029e000a00fca490b5e29145a887d51416191433789f500d2000400f82f0807f229415c804a805329145238271023a00a400180090a0a) (ReplayFast.packedGroup 5 0xc01e8013005a005c0148073022e0034044847708f2043a007c003001e008c523403f91c6000a01ec02b00132904001872f007a002451f403d9482000c0e880d9110d00ee3608a40807300046564037800a362201aca43000b291c0028019148214d40014005948228fc0028008802b000c00a8a408067000c42380330fd2285c1ed8115148d00ce18e899d16be0452018c00300821e52006c035001900be01a8046805b00d42b64017806a005a010c035004100ae01a8048805300d45de401f806a00ea00ec035006d004e01a8bbe801b2efc2b6885f0006291c0048507023a09fc009800d02b6251200cc009147e00ba009c08f00a5002601a8a4100120744009400984e60022009c043002629040048a47177a26b406c843b0bae174418c86590089004e5238001001218d45208009006200e406c80d1052a2d0c5f6801f005a35d46768013006200e40048a410bae00b4351803c8027000401c80091482175c6568c7107a6030c0c7806f005602cc6e3802919861b0419b85dd030a381c00e80331cae26b40078ddd00c2184401e8a431b121fbc00c863700262cd45e68de516ea013a01ec15902aa0f6c0af403180121c6401e402f948e00bc0428a40805f11ac5204027947e00bc00cc027030e0062010c021147d00964b581bd0096395c012402b9482330c078400794ae001a00fcba10011003e01a800e803728fc41680510fc604ac00d400f801229140078049003e09cc04a8a47128e2902007c009001e01540158a46801f00245228a47023a003c018803f148501561ba8a44800f12f4003823480a708e4104404f806a013a028ca3f0e2a01ea00fc01f0005012e025803500d5013e0318a46806300c4004404d80020dca025c04b092d00060008002809700d4057404794921e4c3734017802e2922016c02d1491010e07c8a48807f063452440218042292201dc453149100e64738a48806f22dc5244033944a292200eca291491005e00b8a2f0e1600744168960803b290c00180d9002e29044988a2f04e6076407c8a3f026a27f40b2801c802f005c2b28a42802f291c0028a40802b0474233400d948e141c08e80fb0e8d001e0018001007628fc00680ab190a001c0b8890d1481001e00180351492001c5178bf51481003652380351492001c5178003002a00f40ac80d9169609cc131800d0afe04740e18c87190a071c00083db14820a4c05d8418802b0744520400d85fa0054523803b147e1d9c00182730002056c330800d08ee211c5468088802b00ec51f8a47023a00d4524800301b2070c6438c85038e00041398007145e005401a8a49000e28bc52382fd1706)) (q (ReplayFast.packedGroup 3 0x3c0158a3f136a1c54014882d131e26944ca8001003e009a000c037007600e40008e07000a002401a80111cd600346ee8019147e00fc5238017002a371c6388c5f198626d441683bf0036001c1558de507a6030c52b883905821fbc0058d750c3a241c72b84990c2229bc5e68b75004a002400b8a47003229040098002800f00e401d8a41000e1b7c4268bec803700d40028009001e31c451f814100421fcc00e802e8023290400280350012000c5238017001a175c00c8a3f0e2a26d42cd8157021e00441c482e30d92006c0f18461026200ca009c04d00620f32006c019000629045238535147e0024520800f0002) (ReplayFast.packedGroup 0 0x191482000c29a8009006a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8900400200000400000a000000004000000088000000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8900400200000400000a000000004000000088000000820200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900400200000400000a000000004000000088000000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 87, 91, 122, 157, 159, 182, 205, 218, 228, 231, 235] 0x8900400200000400000a000000004000000088000000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
