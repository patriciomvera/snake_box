import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1887092ac)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2022043f841) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61b43584b) (leaf 0x12681c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c629c51883) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023045f8a1)) (.fork (leaf 0x10615d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a625c49883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61ec39863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b61742d853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x110a1f)) (.fork (leaf 0x1762b45588b) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b234464889)) (.fork (leaf 0xe61ac31823) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1762744d88b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1dc33837) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 61 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xb215c2a819) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19224444809) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0x120810))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x10f195) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1d439855) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xba16c2a84d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x7)) (.fork (leaf 0x17a2c45688d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21a433849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2b5)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x12622c41803) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1be3446784f)) (.fork (leaf 0x1d61ec35863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xbe16c2b81f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1aa25449815) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426849) (leaf 0x19222424809)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023846f8d1)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c234466851)) (.fork (leaf 0x1021c437831) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023f470881)) (.fork (leaf 0x1762bc5582b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d6334658c3)) (.fork (leaf 0xde19c23827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x105145) (leaf 0x1e23bc758af)) (.fork (leaf 0x1422744d895) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e434859) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbe15c27847)) (.fork (leaf 0x1e22c456891) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1b21e42c857) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ba3546685d)) (.fork (leaf 0x15623c45883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1da1b42682d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22c454889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19231c61847)) (.fork (leaf 0xe61ac33863) (leaf 0x121892))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1722644a889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21dc39837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7a0d416825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xc21742681d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16224446889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635469893)) (.fork (leaf 0xf61dc39853) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x6a054)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3446684d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021f43d85d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62dc59893) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 97, 35] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x18bf102ae)) (leaf 0x16e2cc53837)) (.fork (leaf 0x1ae15c29817) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2022043c861) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de344678c7)) (.fork (leaf 0xf61bc3582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2b81f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x13a2644a893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc31853) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x18620c21803)) (.fork (leaf 0x1de2c45788f) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b617c2d853) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e234467851)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc558a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b633c668cb)) (.fork (leaf 0xde19c31847) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1da3946686d)) (.fork (leaf 0x1b62744d81b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x106605262))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1722d41c835)) (.fork (leaf 0x1622bc48831) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 62 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21842c857) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x11e23445883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be33c4784f)) (.fork (leaf 0xda1ac2682d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca33462845)) (.fork (leaf 0x1021842e851) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21d42a835) (leaf 0x130830))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xba16c2681d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x104139) (leaf 0x1da3a4728a5)) (.fork (leaf 0x14224447889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x5b036)) (.fork (leaf 0x17a2b45282d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21a433829) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be3746d89b)) (.fork (leaf 0x102a03) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762dc59893) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2bd)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b452825) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2444788b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1021c434851) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023c460881)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b633c658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1de3ac678af)) (.fork (leaf 0x17a2744a88d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1ec3986b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2d459893) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1b21642a849) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13a2444688b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc35867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e2b45588b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ae31c61847)) (.fork (leaf 0xe619c31843) (leaf 0xced96242))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee37c6b897)) (.fork (leaf 0xee1cc33857) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc56891) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ba1742a81d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x12e25449883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61dc39853) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x610a212422843084)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61b435863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1e634c59873)) (.fork (leaf 0x1422744c821) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2d452895) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15787e)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2022043e841) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a233c6584f)) (.fork (leaf 0x1d61bc35863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x18e31461883)) (.fork (leaf 0xc217c2d857) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239464869)) (.fork (leaf 0x1a626c49883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3544a855)) (.fork (leaf 0x1e61ec39853) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12620c09803)) (.fork (leaf 0x1de2fc588af) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1be36c6785f)) (.fork (leaf 0x19a2744888d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762b45582b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d236464889)) (.fork (leaf 0xde1a433827) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee19c2b837) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822c457891) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822e45b839)) (.fork (leaf 0xc21642b849) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19226444809) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1b43584d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622a453889) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f859) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae2644b893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1cc2a835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba16c2a81d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e63ac71863)) (.fork (leaf 0x11018f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ae35469853)) (.fork (leaf 0xf61d439853) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x4e01c)) (.fork (leaf 0x1622b44682d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2744681d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1101d9)) (.fork (leaf 0xf61cc3585b) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2b9)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca324628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x10413f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e63ac728e3)) (.fork (leaf 0x10f18d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e234466851)) (.fork (leaf 0x1021c436851) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023e460881)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b63346588b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10c145) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17a2844e88d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e42c839) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb215422815) (leaf 0xee19c2b847)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc21642a849) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1962ac45883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd619c31823) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1722844c889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1be35c63897)) (.fork (leaf 0xfe1dc39867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc568a9) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ba1742a84d) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16228448889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x79072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3344684d)) (.fork (leaf 0xf61bc3686b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e638c69873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c6989b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x18ff1862e)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x20220438841) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a632c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1aa2744a893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c45782f) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023846f8dd)) (.fork (leaf 0x19a2744680d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1a233464851)) (.fork (leaf 0x108a0f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762bc5588b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e3346588b)) (.fork (leaf 0xee19c31847) (leaf 0x123816))) (.fork (.fork (leaf 0x102145) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c6a859)) (.fork (leaf 0x106a0b) (leaf 0x107607262))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x20230440841)) (.fork (leaf 0x1622b454831) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 63 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1722d44c839)) (.fork (leaf 0x1b21642b849) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19623445883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b42682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d22a452889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19e324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b22644b889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc39867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21742a84d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da394628a5)) (.fork (leaf 0x1a224447889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b635469853)) (.fork (leaf 0x1e61d439863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x6604c)) (.fork (leaf 0x1da2f45682d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21a433849) (leaf 0x12589a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba36c6989b)) (.fork (leaf 0x104a07) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x20238440861)) (.fork (leaf 0x1762dc59833) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x63e)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xb215c2a849) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13224444809) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d439855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc21742d84d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e6394718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c428831) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x5)) (.fork (leaf 0x1da2b45588d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d636c678cb)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x124818))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(finish h)⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xf617c2e85b) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15a2744688b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762b4558a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b232462889)) (.fork (leaf 0x1c61cc33863) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1762744d893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc2b837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc56831) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ba1742681d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16625449883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61cc31853) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61b43582b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b634c6589b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2d44a835) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x188f0a2ac)) (leaf 0x1722dc598a7)) (.fork (leaf 0x1ae1642b817) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1b632c4d85b)) (.fork (leaf 0x2022043e879) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61b43582b) (leaf 0x12689c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c62cc51883) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10815d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x10813d) (leaf 0x1f23a472869)) (.fork (leaf 0x16626c49883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3746a855)) (.fork (leaf 0xf61cc29833) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11620c05803)) (.fork (leaf 0x17e2c45788f) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b61742d84b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15a2744888d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d234464889)) (.fork (leaf 0xde1a433863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b62744d88b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1dc2b837) (leaf 0x105603262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x720dc1a833)) (.fork (leaf 0x1622bc54831) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 61 7 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b21642b855) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15226444809) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21b43582d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1be17c2781f) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e2644b893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c63857)) (.fork (leaf 0xfa1d439835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea1541a815)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0xfa1742d855) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10d18f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ae35469893)) (.fork (leaf 0xf61d439863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x87)) (.fork (leaf 0x17a2c45682d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a433829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xb215c2a853)) (.fork (leaf 0x1762d459833) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2b7)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x14622c41803) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b616c2981b) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x10e18d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e234466891)) (.fork (leaf 0x1021c436869) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023e470881)) (.fork (leaf 0x1d62bc5588b) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c668cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x107145) (leaf 0x1e23bc678af)) (.fork (leaf 0x17a2844e895) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e434839) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xde19c27847)) (.fork (leaf 0x1622b448831) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1b21642b819) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19626c45883) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1d22e454889) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd619c31843) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b22644a889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21dc33857) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xba1542681d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a224446889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61dc39833) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x73066)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3746684d)) (.fork (leaf 0x104169) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021f43d83d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x18c7112ae)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1ae17c2b847) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x2022043c841) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c631c61883)) (.fork (leaf 0xc217c2781f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61cc31833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12222408809)) (.fork (leaf 0x1622bc4782f) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b617c2d84b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x10d1df)) (.fork (leaf 0x15a2744680d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023fc778df)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d633c668cb)) (.fork (leaf 0xde19c31827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c457831) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 62 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f22e45b839)) (.fork (leaf 0xf21642b849) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1c23746a89d)) (.fork (leaf 0x13623445883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de33c4784f)) (.fork (leaf 0x1da1b43584d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x10114b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622a452889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca35462845)) (.fork (leaf 0x1021842c851) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13225c4a889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1d42a835) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ba1742d81d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x16224447889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc31853) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x5d03a)) (.fork (leaf 0x17a2b44682d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21e434867) (leaf 0x12581a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be3746d85b)) (.fork (leaf 0x10317b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1b235c2c857)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2bf)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc21642b855) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x19a31461845)) (.fork (leaf 0xbe15c2781f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2744a815) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be3646b897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e29c4782f) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11b806))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d639471863)) (.fork (leaf 0x19e2bc4888f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x10e1d1)) (.fork (leaf 0x1021c434831) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x20238460881)) (.fork (leaf 0x1d62ec5582b) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d633c658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de3ac5786f)) (.fork (leaf 0x13a2544681d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235464859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1762cc5589b)) (.fork (leaf 0xf21642a819) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2444688b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x129822))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a232462889)) (.fork (leaf 0xe619c31823) (leaf 0xcf597242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee37c6b857)) (.fork (leaf 0xee1cc33837) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2dc5783f)) (.fork (leaf 0xfa1742681d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13625449883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61b43584b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227448821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021fc3d83f) (leaf 0x134838))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1578fe)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1ae15c29847) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2022043c871) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be344678c7)) (.fork (leaf 0xf61bc3584b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19631461883)) (.fork (leaf 0xc217c2b84f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239454869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61ec39833) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c45782f) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b61742d81b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c234467851)) (.fork (leaf 0xde19c2782f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d62b45588b) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e334658c3)) (.fork (leaf 0xd219c23827) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1da394668ad)) (.fork (leaf 0x1762744d81b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e22c457891) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722dc54839)) (.fork (leaf 0xc21642b819) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1922a444809) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b43582d) (leaf 0x128820))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1722a453889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842e859) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ea1d439835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xfa1742d84d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12223c46889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61d439833) (leaf 0x12c828))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x5602c)) (.fork (leaf 0x1da2f4568a5) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d636c6584b)) (.fork (leaf 0xf21a433849) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ba2744681d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be3746d8cb)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762dc598a3) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2bb)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1c23746d89d)) (.fork (leaf 0x14624c41803) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1a233c4784f)) (.fork (leaf 0xf61ac2582b) (leaf 0x12789e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x10813f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1aa2644a815) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xda1341680d)) (.fork (leaf 0x1de2fc578a7) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b616c2581b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d6394718c3)) (.fork (leaf 0x15e2444788b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233448851)) (.fork (leaf 0x1021c436831) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023c470881)) (.fork (leaf 0x1d62ec558a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d63346588b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1422744681d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23646a899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5989b)) (.fork (leaf 0xf21642a849) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3746689d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3384f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1762bc568ab) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19e31c61847)) (.fork (leaf 0x1c61ac33863) (leaf 0xce595242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b22844c889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1dc39837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xde19c17827)) (.fork (leaf 0x1822c4578ad) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec5783f)) (.fork (leaf 0xfa1742a81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a22c448889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61dc39863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e638c59873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x17a2e45a895) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b3)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x20220430841) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1be3446788f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c632c61883)) (.fork (leaf 0xfe17c2d857) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x15222414809)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b616c2984b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2b44680d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c234466891)) (.fork (leaf 0x1021c437851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b6334658c3)) (.fork (leaf 0xce18c23827) (leaf 0x123896))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43a869) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xba15426845)) (.fork (leaf 0x1822c456891) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xf21642b819) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ba3546689d)) (.fork (leaf 0x13623c45883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae324638c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x121812))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1422644a889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ae34c63857)) (.fork (leaf 0xf21dc39857) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc21742a81d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14224446889) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61d439853) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x6704e)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d21a433829) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021f43d86d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1722dc5a899)) (.fork (leaf 0xf21642b855) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15224444809) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be33c6388f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca31461845)) (.fork (leaf 0x1be17c2b81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d632c5586b)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf21d439835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xba1540e815)) (.fork (leaf 0x1de2fc5788f) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc21742d81d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x85)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x124898))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de33c5786f)) (.fork (leaf 0x17a2744a81d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762d459893) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2744688b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e2344678cd)) (.fork (leaf 0x1de1bc35867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x10ea1b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d232462889)) (.fork (leaf 0xe61ac31843) (leaf 0x122894))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b62744d893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1dc33857) (leaf 0x131832))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4578a9) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023045f8b1)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a472869)) (.fork (leaf 0x16625c49883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e636c69893)) (.fork (leaf 0xf61cc31833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc5388f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16629451883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043f879) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x250449d82a087f312c41fac5bb0b1d0fce51d8a4117010fbe4e383ee87e3286c5098b8085070a0c4c783ef93960a821f6c30f05350fae5b485bb016208d21f1c69d0d322d9407e83e1824e04a414f43d9979220021e9c5bd0b1d0f362c783cb877e0ef414d43c996d208fc5dc823a8507262c141898e878f2d94239809701e90ec61d983b105350cc64ae8330875f0ddc1be829e8757403480e4301860239821d4c3011cbd0e761808e5c87330c0472d438d8602396215fc2bf1ae50e2e15f8d7087130afc6b74383857e35b21c0c2bf1ad50b1e1638d6486e70b1c6b14371858e35821b7c2c71abd0db61638d5c85930b246a3436b859235121b4c2c91a850d9e1648d4086cb0b2469f4363801634da1b0c2f519cd0d7e17a8ce486bb0bd4671435b85ea33821a5c2d519890bae1758cb4868b0bac65942ef85de329a17bc2ef19490b3664b82f7059a32221a1c2f719090d065af869e867f281c6188a0a866f02dc24d8118866725d4198ca3f14090cae3d88c030f5d0ca61dc829a814f029c14d4303854a1a3c4b58686860339540008e5685ff0464017811e85fb1b1450242fb812e023a178ca6114c60a7216ecb6d069e015c1ab42d796ce1ddc5fe8774859f32f465f869a859334ec1548d3c858f35646ad81778e462da40bb8b72858735245d98d4a857f359c1568d68838f1b1c5b5410d9a52349c6808baf1a05002e0058d171a49002e17d810d05ea33a41798cdb05e2332c1758cbb038e0b0c16382c9059e0afc005901b2032312a005c00b18b10afe15f8c66859f0b5c63842c9859e31fa163c2c9191d0b0e1618c9e838f0b74656410d85ea0bcc16a82eb05de33f467f8ceb19da339c66b8cd9199a331c65a8ca7021a0b341638c871912320c63b81c718e9043664b810d19210bee17a82f305aa344c68a8d011a060be467c8ce719b2331465e8ba1197d0be66818d0119d62eb467642f785ee31cc1518c7485ef0b1c63b42f599ba0aac66f42f385aa0bc466442d585e60bd416a82cd058e326464d8c93190e32246418c77038a31d217ac2ef19510bce1758cb685e30bc417782dd19550bc61758cb885df32840018ca285d732bc1528cb085bb0b0c16a8c9c85870b241618c8c85930b3c1648c7c859f0b5c1678c6e85af0b5c16e9019202e312216ec00b18ad0b5e15f8c6485ab0b0c1668c8a85870b241618c7a85930b3c1648c6c859f0b3c16a9017202a311a16ac00b18a90b3e15f8c62859b0b0c1638c7885870b241618c6a85930b24166901520263112166c00b18a50b2615f8c60858f0b0c63482c7059240448078c408593002c62742c7857e3172161c2c3058e404c8088c42858f002c62842c398be0afe5b08c5a80172d74626400980122fec00542b580122fe400542b380122fdc00542b180122fd400542af80122fb4005400780122f340054005800a2e4400342ad800a2e3c00342ab800a2e340034003800a2e2c003400180022e2400142a980022e1c00142a580022e1400142a380022e0c00142a196c62d7c5be429f96c22d745bd429d96be2d8c5bc429b96ba2d845bb42999676002a14bcb3700150a5659a800a852729440054291949e002a147c8c5000d0a2e4618006850f23040034283917a001a140c885000509d6397800684d31cb400342678e56001a130c725000d0976381800284b31c0400142578dfe000a12ac6b9000d094e3598006849b1ac400342338d5e001a118c683000508be33e8002845b19dc003422b8ce6001a114c671000d089e3368006840b19ac00341e78cd2001a0f0c667000d07663188002839318bc00141c78c56000a0e2c629000506d60038627000906ce0038625000906c60038623000906be0038621000906b6003861f000906ae003861d000906a6001861b0001069e00186190001067600186170001064e00186150001064600186130001063e001861100010636004860d0015062e00486070015062600485ff0015061e2ea8008830b174400441838b9e00220c0c55d001105fe2ad800882fb1554004417b8aa600220bcc54f00110556255800882a712a40044151894e00220a7c3010009053617f800482970bf4002414985f600120a3c2f90009050e17b800482770bd4002413985e60012098c2f1000904961778004822b0ad4000411185660002087c2af0001040e156800081e30aac00040ef85520002076c2a10011039614e800881c70a6c00440db83260012066c1910009032e0c780048193063400240c783160012062c1890009030e0c380048183061400240bf8306001205ec181000902ee0aa8000814f054c00040a582a20002046c14d0001022e0a480008113051c0004085819a0012041c0cb00090206064800480ff031c002407d818a001203dc0c3000901e6060800480ef02fc0024075817a0012039c0bb000901c6046800080df0224000406d810a0012034c08300090186040800480af01fc002405580fa001201ac07b000900ce03c8004806301dc002402f80ea0012016c073000900ae01a8000805300cc0004027805e0002012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1b5e18e832305350bce5b985c516e605d417946d381be037414d46d1940a30b450546c79b521ef46d546378546233432e86368d77275c4ee8b808d7301a414f46538ca632521aec35d1a3d18be3178fe08d6f18bc7ef42cf859e3302311c62319a11ad60cf81a106511ace5b6804b00da0d4218ac311062a2b6455046b196d202dc14482348d5f23ec5b646ad95622aec25246ab955a2acc25246a788d211ac5b686a5914e264a1bfcecd06fe3b3a34fcdfb104637f234ecf1f139a3c82344ca230aaa281c46a829c8d0b2db41a7814306a11a0e473831f140d1a063e481e50542001414f467f9c76106c71c467d9c12382c6fd8dfd1bde2f2c6f3467b9d9a250c767467993b22e0233bc80f16d10d4e1a98b6c8ceb2d9407a8bab01e514fe29f8b728ce70ba426e467182ea136a337cb6d0cdb0d5c5ca83528c232adc308461587f61854150466b82e621c45b4466996222c2c5c0466795b217545504665939227145c043f587ea2dd2331c6990d3a19865b280fd172a03e232acb69016e171411a45f996d2090c11e44d78c8223e2267c73f0e8e0a7220dc87716d50d8e2678b7486bf058c2b9434b96ce058c13981b885f31d5c3ac829c85eb135c5b942f38a8e17e216ac2a30c6d0b263a9874b0539058e0b1871916cd0b1e5b688cb156a2402161c96b12ce0a7215fc11d174e048a080c41f08362dfa070ca09186e2812005c2c30caa0afc16382eb1aae0b241af834b00160b5417982f51a6e34e417c810119da33ac6948d27197a32fc07086d116c904066628cd906c633ac693810119990d8e6738cd519ca33ec6878d171a410d2e1a58cf506c60434685435f86c604341af8d0f1a46002c69c46558c563602161cd951b2619546c182c31b0919561758d5306e60e2c1b5c62b1afd0bae1b5865506ba348c175835f1a21195669a835d1a2e347a1aec2eb1a1a342c17c82ef859a33c2175c2cd069633da166c35d0caa198417582ef0ca60b32330c2cf198519563118cd28ca7324432f8c928ca3391c0038e488c8b3a140028e868c6b3a4c4738e948c673d4424f8f4e8c6318c47d98ac91f6118c65b686311f622b2c7d9463196ce3ec42988fb28c5f3f742d38fda8c5b3ff415a8ffe86c34014004900686bf0d2c67d83610c460bcc66b434b86be18b4167834a8c5b188c66a42cf997a0b3c5b280a3197d18ae6ba8b6b0eb635da314ce7916e60bb473b4627848e088404d8a1d16c908d611a8b688c4b10ec14e88d9140909966fd82651bf9188e66680b9199d18866938d290df61be4150461f9d8e3b6c76e8ecd1d9e3b045f08eb68c3b2db446a8a230c7e23e230dc2a105560a7a30cc2e3063a0ada30bc6430ef1185645089008c27207c40e83fa8c232a9c6198aa28c1f1eac130822d0541183653a8c2714ed09863d382610f55182e1cf8395053d18265b6853105b9181e5b485a9015e0a7a302cb6902da16aa301cf1f1e42277a300c1e5036d0ca61da8328847f08fc5b445ff9546306c55445958b2a2dd22fdc40d0272104a2fcc2e909a517de52b8a59053917ce3b98b668be31d145b545ef90822daa2d3cb170b4e2dd22f6c1e903d60a6a2f5c85d04ee2d9a2f4c131053d179e290852516fd178e429885110ae2d945b3804d01ed17865bf8285048608ea2eecb6703362d9c0b081cf037d089612281610449176e0b982348baf07ac04745d591b6238414e45d3898212fc14d45d18a46149c5bf45cf914e28644b485c99626262a2e0c98f184e26422dfcb730182036c26c45b3875e0d422d5c245047916a611a823b01821676123829e8b07216442e8b6508e615fe05080f48afb09ec41f457b87de103c2bcc9db13c20a822b9c21f173a088a2b8c4dd176e135a2b5ca3d14862e022b3c2e1085a103a256c5bd0959158e4bf86cb1409158605f829e887725fc21d455d96d61cf43f9883e8ab72dac36288590e6e21dc42045598fd21f9c2abc8cf053915564be88cf140d14d629d85348aa7216441f45519b5e37122a7cdfb049637f229ac2e906e9129659384a484671cf401fc70d0e0900f67e282b11f8d00ee78f84231e4100e629a803b007200fc5b3803d16da2af41198b6a8a970e942c94267974a0472119cb6516da288c5b388590e6e099c11945358a6a2daa2a4cef11e0d0abe7ad82af1eb914de56c8aaa89e73f9c2794535807200fc01e8b6d00760c2c5b3452f8962163a28acbe50b2d144640c8b6889f32dac3628842895312a47f844f389523fba278c8d311f1133e2cc8bc50b1d099e5b3877304ce1dc2266c7130541132e2d284c983da1652119c6c511921bbc47d823307f5131e2d2859489871edc3dd8b80895f24dc6018934895b07b42cd44ab96da23e461588f689533fac1598fec894f1fd43f9829c894b2cb45c044a3916a0a7224bc8c90891124e39d8aaa891f2da440c8c211021122e3d38c130f5111f649e893f170111e65b3877118261dba23acb2516562e02237c8b5125911b64978c2b12590c2e5b288590615118e4538b1314e111665b587431089114e44c88f888a313645ea84da889325d451f8a0e887b1fac422443b92fa0a7221cc7eb16e910de15985d68813164c5ba430b96ca288c36286ec860b0c2c182829a87db0c5c1f6440782ea134a202cb750fca100e58c8afc8803108420e829e87fb2c445668b4487f7) (ReplayFast.packedGroup 6 0x18d23c7ce011c2d1e267008e1c8f0b18ac6f547839baa37aa3c0cdd51be1186e30d8dc486cb0d946d046819b12368233fc3651b3519166c48d9a8c6318c43e58f248c6318a43db8f108c5318a43d88efc8c530e343cf8eea871b0dbc33f8ed486df0d143228ebe868b18a41a2836f071a39aa314c6291d510d1631883450f2e38ba318c62f0f1e3862317c62d0f12380a316c62b0f0a37b2315c62b0f06375a315c61b0f02371a2f0cbc50b462da42cf85e08c370e043158db087030d941c08d9c85f70a9400983b105f50d961b683651b1500de007800d054601941828036873f0e7c4a2894b072a186a2e6c7c303ba1a02119c2a914be1fcc119454d96822792169c54d05a50b462e682d0859b0b343f842f7859a346c17b86311a5d0db6166836d0c5a347201ec03d0c5d1f8e01e87e28f9f1f3c3f148639f1e3e82423cf8d1f41210e7c78f9e90833e347cf483f9ee23e0241ecf711efd20ee79f83a8906b3c74798482d9e363cc2415cf1d1e5d209678d8f2e90473bc4784481f9d923b7a40ececb1dbd20667648ee0902f3b2c770481587123aca180ce230601204e7128300902337e4706480f9bee3832406cdf91c1d1ffe6e68de08ffb373c6f1400b801636f23fdc00b1b751fc668d836c859b1fc41668cf28fe333bc68443619fea0d821c5cff306c10dce7fa8ff886d73fcc7fc42eb85d636921a1c2eb1b45002e175800b1b4d0bbe1a18d8c85d71fc41b5838b06e60bbc1758d548fe30d0c6c847e58686363a1b0cff706c112a67f484a88c5f3f6431747e39fae18ba35bcfd50d6d1f467e986b6807b3ebc01e47cf9f5a00f2329cfab0ca518ce7d486528c473e9c31143a99e9a0ea21cecf4b07390abe7a482af0c663d52157c2af1ec11f2e78687b79df21ec6773879f9da219fe75d86458c523a921c4ce7307110e0e738838286e339b41b846359cd20dba314c38d0c6a191473386291cf519163228e888c6b18d474b43019c6e0c021b3ce3506cd0d6e718835a8ca338b41a2438d8f2e0e343288e2b0cfe38f2328c6511c951e5e70a878f9bfe1e266f487859ba61e0e6e187819b5a18ae6cc838186ca361a1b6cd2d05ed0d96318862b07020db46a68d2b06c918ae3158d788c633464316ccef1a090b3e64182ce87573204167436187560d84316900286c30d8480543ab875618c431690008c630d84804403d807a3f0c3188fb8807b00f47e646538ca63f043188fb68ca700f47e546238c463efc3188fb48c4700f47e443a9875218cc7ac43a9855e3d921cec39d0c663d5a1cec2af1ec50e661cc86331ea50e661578f5e87130e241cc86291d050e663228e90871318d474f438387060e243148e808713191474743838c6a3a721b8c371070618a473f43838c8a3a321b8c6351d350dbe1b783710c5239f21b8c6451d150dbe31a8e9886030c041b7867f1c890dbe3288e5286cf0ea41b3867f1c850d9e3288e5086b70e741ad867f1c810d6e3288e4e868b0e641a2867f1c7d0d163288e4c86870d0c1c482ef1aa20dc21a1c62b1af90bde17b838306de0d9c6a742f78c5635ea167c35b0c460b3c1a282f70686194a325c64b0ef3013c5b244b7896e2dca2f4ca5f0e1e1f9438243579e8a3d0c50f42b780022db41ab82dd0bd20ada2d4c5a916d10f365ba85b907991dde5ba85bd0799055e15481a302de055a33ccf1f1e42180c33c46a788ca1a9a345c46516261a9a343c2a50d161a1a348c2a50d221a1a047c2a5012a023a339cb730b7219ca30cc0010c31185e5b387b90c2d1dd615280d10162023a300cb67009618023b9c2bd11562c4c4c6403f855200fa3b8c2a5016a023a2ebc2a50bad16ae5b481690b55019e031806715b21e9a004c009169d0f4e0048b4e86330c4418c833287832dd41e083d28edf2dd458a8a5d15f90fe61fc8b748ed3104c5ea84148b2f1b2c3ef8302837b105c5d3841083772d9c0dd8bb10379164e5ba859717d2164a133c26702411d9e4208b6a819f0aac067475d8b2e2dd22c7c58f16e916662cc8b7489a7134c5b9475b902e2da23aac81316d11d4e00388828e8f1de45b3474580022242158c2b115c91cfe1598b3c8beb0ad42fa40f981f22d92399c84316d51cc641f8b6a8e5f000415b472d92022db2395c8ff16d91ca615481568e4f0a9404740f381e62d9207ec0fd16c903d607a8b6481ef03dc5b240fb81f62d921a7c34f16d91c961518036869b0d345b6472389aa2dca26ec4dd16e5136e26d8b7289b313645b94195855a06522afc2b10abd07060e08b668e3306ec5b340878006021a0dbc1b716cd1c460de8b66837f06fc5b3470585521c1211cc23916d108ee11d8b68846f08dc5b442a7800e0a9a11ec23d16d11c2e1ab8b6c86ab0d545b6435186a22db2384c77516cd1c0e3b78b668e031ddc5b346ff8ee22d9a37ec8f916d91bee15a8b448def23f45b646f596022dd2379c009169d1bc657d8b748ddf21145b546ed96062dd2375caff16e9193e57e8b748b2316445ba45fd854a1a1a273c84116d5138641e8b6a86d300242fe435d89c2139c5bf405196d22074247404f80a2013c5b6864f16cd0bbe1b4835d1a6234a469386eb06ba34c40868d331a2e346c68382ef19d6071c67646eb825e2d921aecd1706b91b9e5b5883f1832210a36ecb6b10b215720dcc1b916cd1b6650e86c5067d))) (q (q (ReplayFast.packedGroup 6 0x38721c1c9b7070520564db8814868719341a142ef8c9a0bba1b2c2cf0c9a0d92175c64d05d518a616789b70c9a18a4787436f8c9a26dc167836e868b0b3c32689b706891e1632682cf0f0918b632682cf0c590e36167864d136e0e347744b3b859e193433f4b39859e19343178e16966f1934167861a87031934167838086db1934167836c821b1934167810c8c571934167862b1be11ffe00587fe8ffb002c3fe47cf87561f3a01ec3ab00791f8e1d587e28ca70eac3294633875618ca41fca6d107d20f6536883c873b0d5c1ce43a986ae3d041d44b3594da3db2599ca6d1edd1af635e86c105392cae5b28129008e03f2594c1730e512c8614d8329162f0b9c2064b11837201540df4b0f853a25c444b898a8c87153c7044617955a2acc5c045f396ce185c32187b90be50bb61768b72961703ec5c980f896032634611898e92e325bc4b8829c8be7303c2f94aff9d9a0e7c7674699943a1a6257ec41b10e22da40f683c895f737ec1318dfc88b31fac22c4aeb861a0c4c14d4ae58fd62da237bcad9035e1bda264cb750b7a1322571cb690b8a05d411b4ae1910229a414e4adb9f2229447c94ad5859e19341c086c70aa12b3e50e86c3140d2b3613980f486f30de41bd8b7e959728fc5084ac58142028c4c54abb91aa2ae650c8a06952f2d9407b8b9d01f52a4e1bf8ec11d423aaa547c4a90fa213cc5354a8d918e233414e4a8989de2dca543cab515512a1642c80a116c929a658987fb913a29c2005c64d0ff62a146cb8a7514d2002a542c343001529d64fa8d8294db3d9c25e8f688c9b35240b18d4a87572b647de42cf8c9a0b3c32583aa8c9b2d9c53682cf13fa2d9432683aa94db2db41d58053059d28d651a8b6494d73fec1b04a6985de0baa532c6c71b09296e5b982e914a714ec2694a51950e2a141504485890a116a527c2e1083a06f2526cd29025e349a525c715149322645384a4580ca228a51cca551609230656c892c91470104392428b96da0a8446088a305161cb251bcb2f0b8e105a34cc699131528ce6028992945b14f428f4a2b96da1cac396864d159206e2004cb2d001128a6172872e944b0114392471f8f6a1c7c19542c7858e1cb21c2c385053d285e5958008941b1ed4150489391261d1217bcf871f2d0b366fd88271bf90436166810d05ed27fe027864901e927f61d5804f059d27ee7558ec08f9b36a43e68daa93f33e445438f9293ef03e401a80f493eb36a40eb8daa93e33c7c2198f2093d71714174840d17d610624f3c2a3053527965b982f517a6136a4eecf771f0d0b2e4558b5d05951ebe6e88dd884eb2da438f87af04ea14424ebc2e90b72105a028c05116d120a609085fb07c115e66fd88291bf9095678f85791e41093612a824d131d27560a0829e80132b5400449d396d21c7c28882750f51094e4c982531315274652a88a7156a09a24e7c2e709a5014638f80508643225c3a2431b86420c6c14d49c38156033a4e0c931185224ca4decda90f8636aa4dcc3e101ed1c1e38387048c1f206c30742c798021caa0a2cb6d114e0b1a09fcd291a4e04fc0a2829e90431c1414e460f90422e02113cf171e5506be0d781ab044e183a4dbce6311563992459c3fb054222cc49b42298dfe08a438049b195622aec5c049ad86ba0a7a4d5c8b51132295c3a249a582ee134a4d0c7350e720a724cfcdd91bdd1bde32d8ad912651abe3578c230ded266e32d8ad9126126665b683fb0542228c163426994e209a453c463b8c760b524cbcb6d156a229c115c6fd04561cb24bcc5a50b21256e5b68649158e1bf249dc859127525665b485c502ea1ac24a4c6951185251e4a489471701255e040807d01f525565b68529009a0d3a4a9c239176a08ea4a8c715150e29ba4a7c4d3081a05dc05c848e929b0bb44df840c927b2b3c5578aa892771cdc424492196ce1a140e7871892332dd42de8362922f1d44270491596262dd42d381ed0b29242e2708c150e65242631f82d4920b1d343a4829c9203067c14d48ff8922035422d47bb95a61eec3d5473d8e821cf414e44bd94ca2dd425e8b7291fb29541b185b916e523ee0ae81710e5103665b280d91121222e1dc80d9111523e63a78ad9154123de5b48247015e08e2477c68f1646230a304c2dd0c1223b65658b66918b1cf401f48c3914e21a2460ca7914ee228c38a82a0917f22643a248bd90a21d0c42446158c2a2db22f6c29b0bda055a25bc4b709622c54327469b8d362d9245dcb6703a622e602581ba91631d0c55b8aaa8aff2d94139857e915f0af439748a185ce1cba44fcb750b4a07cc2ca44cb89962dd244dcb750b7a163c44ac1f703ea0a6a448cb6504e6025407a427f84fe1cca447c4bb09720a6a446c1b7177606e20e7c1cf03a60a7a2b8c57116e5222e05a80950bad18463a1861091132d9c139815d0371221e5ba8b1314aa193a442c043034a1c92441c325064e0a6a440ca5d14be0a7243fca5d10fb22d43a2487b943e286450e8b6d16ca14a4026835090ef3cac796803b1e263bd477f48699432262a432cb6b0e6e214437743fd96d61d3436684e0856b288415a886507f9219e5b280fd173e03da3f8cb730b8a05cc26946239f2a188a3e5cf751f090e667b58f4707311ede7918f348f633bec787479f9da63ba21a2c3451d791e5e7538ebc8ca33a9c76146358ca2) (ReplayFast.packedGroup 6 0x1b2c14e86c516ca1b3c42e8b6f13ee013c50f8ac708a52f263628bc58d9e2e0c0bd425b94ba096a5ddcb6b167a1bbc3f58ba596d208f45d28238976f2dac59e886497672ecc5dac15b0e52030410f4bb396d61f840b28b8b10c9116604588e7176611645b587e110a6188a22ccbb50c922dac3f082a908b22d940238b6b0fc22de45b9445988b22d7c36786cd0d962e0c0bd829d16da27f417684d2976b2e14135872897672dac5d6815d16ca08742f58b6b0c461fac5b48b2916e52ebe3678b8316152eb60ae827304392e8e3628ba19446281a5c7cb850e512e1e5b6847312a9096e46788be82f72d94024847301f5022e5b5817b04b62e1c0cf808b16ce1d445b0821d10ba107c2734b8782f6096c3948b8f0e522dac5d0885910a221745b28b4902c6100455b8ba314aa2dc40808b8708c52e8e5c5890a97432dac3a18b8b09cd2e3e0ae8b6696c32dac3f088510dcd19260ef81e3020111665b58b8b0e66214c3248b7a84b72dac5b0845910a2096a5b0c08d01122dac10f821d018203b42f584010202096c5b3827303c62d94388804b16da188c4698a23171d11665b587e11732215c373425b96d61d0c273866b16e505ee5b5817b0112023412d87eb16d22ca45b9425b96d61b145b28b9f011a02245b08b7282f72dac36682a90d960a743628b5f02f6067c0458b670ea2107c12d8b6515ee1f843f58b71043e2da4080824508022e1c46788bf05da134a12dc8650dde217410e417b8e522e845b5841d02f62e2c5b586c516ca11645b480b702ba058c0ad8239080208045b78ab704b52e860ae8b66973302340448b98973f02340448b6b172a214442b8b99962206fc05f8400972b09ec10e4b8796da0e6c239804906a1107e20d8871170d05ee3628b6510a2217420f86cd05521b2c14e88e30d8a2d94367885d0cc203e44338b6d143e013c44c817a883f2d241f0425b809e11e20bdcabd0df9050617e85e516d617642ef85690b0215d42c384fd09ea096c5b381410e52107c0bd818d16e22e2c48586c50d9e2d945a28b9501c60a140728b6904e208825cacb6b057e1cdc377885d02b62e54433417b820205ec26d4b95805a10025c7caf9140d2e2e20d8871170f2e1c5b44b718fc21fac5b485f90486038c110417d90ba2164079804916c905560aa817d16fd13e65b5841b051210d6572890a8283096c5b382a916d6022421a825b16ce2dac3f0885102ca10040a08b6b05522b2458a871716e213e20a0cb6d0a4205045c584f8886b087c10e8187018217ac0768b9516be1b1436786cd0d960a7421a8b8f16d92e565c88b95067e28625cacb6d0a4204025c8cb6b15f210ec3a08730971f233c4fe810102f60bb426e443596ca14842f38473168a10d45c6c0fb00920a7a5c5c6c516c92dc636686cb14930a744408a4889f32dac3f088510dcd09c65b88b6a82cb2dac0b28b7116d109ae200816716e5096e138852916da148c0ae872902ee05745b5810103be09ac10e87e116e619ac432825b038213e43244b87816e08d25b7c6c50d9e2e0c07e4649808e2d9217ec4ff05f909c65c28b8684b704040ef82710382011c5b286c51446214c111824304b62da4438875b15e20cfa1eac7370e01050608081410dce0f3e5b586c50d9e04041e78b6b005a219c07680e310ca21c45b481f50b7a02dc11d43cf857e106c43242fd8ad216042ba85870c9217945b582fd079e2a145b3819f07a90f3e5b582a9079e02843118b648c9302845b28b6f08010c2e5b2864906152e2643883fc970f10045b18b7290c32cbc4304b8582b210021eacb670bd60f525c1c6c516ef04a45b24b7190e22192430cb7316522da21eac15d16210f3e3fa8af901422d94362868885fb15a42c085750b0e2dc45c1851711ce0f3c1ea85690b0215d42c38b8516da17945b58861009600d40168b6710b2188c3f58af916d22ddc17e48618bca2dac1a6806d006601a45c38861150a1c625c3c6230fd62be45b482fd16ee06ea5c2cb6f08012e0e0508b6496fb058c3884b7b90a2215c38c4b7996d6022433588650e212dde24f855b016e046a5b8c3cf07aa1c2c16e814b053e2dbc0508b6496df2dac3628b6f0fc21fac5b4815b048a059411187290ea22cf45b84b6f96d62dbc5b388590dcd2dc62f584e696df2dac0cf81590e520304373885310c2088a5b1c167033e1ca25b0c00f00262d5c447872896bf1b3421d4b5b96aa0bfc2fd829e96b33adc76b8ed90cf63a8c3cb4b5796d619ac3a786ee850f1cb41158286932f2db44538ab50e5a265c143c28705412d5609380ad023d2d4e07a807b01ed2d466d48dab03ba079414f4b4f89362d3605b840c818b06e4062871891db14a44764b4b944628225a4c21d018e08825a3c17705e92d16095812d16fd2d0e0ad81670e5122be1d182e7115d2d060a7829e967f2d9c38b8ab70dfd227e5ba8b3f0982227c2e94b3f96ea16943ae859903e20ec244fc3b1113d0db6526836c967b106c438823c94db2db41a68bdb06a910fe50f849f087e283a519c2ad054126b65b984d309ba02fc4d649fd910222fa41dcad3127e270233fca331319188e5b586c50dcd186e3268d9716ca27f4681867f0aa2299430d435786ae20ea1ccca6d06ae0e621d5c3ab0c450abe1ab82ae8fcb19343f24635936e18d21b8c9b706e118be32682cf0c5e)) (q (ReplayFast.packedGroup 6 0x2bbc4b48a3882ab022c5b585810b0e17e404585e512d22dac2c085750b0e16140aa88e70a2e2814503849f143e287450c8b6516da0c6434b808909161fac438890a8d2f0a2c5b94155811616042c38155011202341458b728bf32d9c0cf85f902ba2d9a2fcc72916e605cc3358b690fd61d3c27040a381461a6a2f7cb670a5208aa2d9cb67033e287450c8b6516da0134294888889df2944001829e891f2e245b5448b96d62da45d280b7018e17ec39b841f053e0f84273820702f9059604480c102ca15ca1e9c8510e7a1cc20c2c7e116322c120aacb7305fa022c2f2805512d215a42c085750b0e061445588a702aa1ca427e850909a6136c09c84ef053e0b7450f833e830b06140b18b13156e29c20c2cb1316e625a41548b6b0e5214242f884d309b62d8409c84ef14fe2a0c14f800314a2278433f8993131a2d9434b8b9509ce06145b588750bde211411886cd0539061643783f082ab022c2f2896916d617642ef85810aea056c24584d309b604e40c28a7f15060a7c19f8b6d16d6287c50e8a1b05ba2d940248a6d02aa001c1f8856b15ba21d41e98af31215122e5b684f5067e1b6450f8b6505ba039414f42fd811617942c085750b0e238c17e443594e6303c53c43cf800610b414f42fd913a064c0d3888112d20aa45038745143a28645b282fd011a142417684d285fb0bf40b1815d16ce064c0d38ab715c10bf65b682fd0a522d9c1458b7285fb1ca45b68b6b16e62ca43358b690fd6242c5b3827f04550a2e3948b6b165219ac21a422b809a06e20c3cb6d061216ca0a8c15b048a15ca045c08b16d61b3415486cb053a01544b485d90bbe15a42c085750b0e2dcc14584fd05fa19ac0a887e1163221945b3852916da2b244678a19112e25244408a4b045505465a18b6b0d9a0aa4365829d0d8a2d943678969011219ac0b9857316d2061c3f5848f0146227458985cf131a2db42908b45085a054414f42fd85520a7444082fc85172dcc5b586cd05521b2c14e86c516ca1b3c4b48881113a2c4c17e808902ce19ac0b9828b16d61f8444e8b7312d2022404681670cd621941e7814f053e2c4442b8b5685172da43f583cf029e0a7c1f081510146122a115c22b0515123e5b5848b972a2eb437784598e6e2d9a17ec89d12d2134c17e43cf89ba0bf6176826b91b21d12126c17109a505465b2898b10d2287c5b680e380922a5a045c5e516d61b145b280550bb2177c2b485810aea161c2c285090a0e13d404580a30d9a0aa4365829d0d8a2d9436789690b9e220444e8b1316da03944c5898d143e27bc3a282ed086210a45b68b6516e609ac299829f07c22dfc02480f706a2038c21e408b96d61b3415486cb053a25a41e7808b12d22dac36682a90d960a744678a19141e14fc3628b6516e614f4224825b16e6127c5b582ed123e22b420680b9016e2da43f5887113a60544135808905ea053c08e82fd053d0546394817709161ea4247867716ce2b9c5d6804d049a17345bc408b96d61b145b28151176a1f840458b7282a32dac3628b6501ca1b3c14f83e10092198407d8151143e116421885f90a662dca2fcc26d16fd11665b586cd05521b2c14e896902390f3e5b688cf1432225c5078b730a66290c51e811d086210a44ef8b7f000e27f448383cf0e59114e02d829e887b00cc15f43cf95862afc5c042fd93c2000c150426b96e6059c394814181920bd2045c01b02ce1ca404580c71765047644e8b13132503960a3814b0cd9022e0ac804d053e051c0a5835280ab0aa45b585d90bbe15a42c085750b0e0bf40a0808b0a1211645af86cd0d960a742fc8b6b0d9a0aa4365829d0d8a2d945af88cf023a02241358b83087a063402a86cf0d8a03b4072843f13ed015610f87e100aa09bc1e78b6680ab2dac5c18b1116de219402a8bba887b04042998b72823b2dac394885d16d61b3415486cb053a233c36786c516be2e0c5e4811d16d605745b38737173d04765b78b2b13ee00b45b3843f0e6e114c133811d16d2106c21e485d970a2d9c2008bb5018e1f845db45f996da2f2444e888111b21d1420082ed04d61ca406482f488b3022c284814105fa2dac2ec85df0ad216042ba858710ba17e45b587e116c22d9c373885316ca011c22c45f98bf22dac044821d0bd61b9c3f58b6902e62dca2fcc72902ba2d9c5c78b711216106c43885f8971f04042998b7290bb2dac42e8bc516d61b9c5b0885716ce2e645c74bc5976a10025ddc41b054d2ece5db8b6681cb2e0c36780ed01ca2dbc016811c973f2dac10085eb17752e4658a8b0490bb1f845da84008c930ccc51f862591be189222ccb6b16ce19245d687e116f61b9a045c14105fa17945b585d90bbe15a42c085750b0e022c28b845916ce2ecc2008bcd08b22d9c5d984010116239c5b5885d12d2286436c8bc5140d2176045845916ce2ecc20082a916d62e445af86c50d9e1b343658b8305520a745b288e7158e22644fe885d01f6013c37e8a18972311645b3808b11ce0aa45cf8b6b10b22e445d14b9f811611645b388e705522d945cf8ac716d602240b18b8b12162bdc2314b9f8e522e7c5c88a0714312f365b68bc9179a2dac42c87370c46139c3f58b8b16d205cc5b94bcd96d62f245b28473025205f439b8b6b0e62139c3f5841b16d202dc11a817316e5217650f8a0f0e5a241a229c6cd0552) (ReplayFast.packedGroup 6 0x2ece44e8744974319ec5b64b9f9d9a2f8476747b78f6e0e625cccb6b0e6e21c43774b9791c60be25c7cb6b09ce1cc420d8c1f0475155e46a855697172dd42c88be70eb92e265b381c1172e06fa37ccb6b09c2302c377412f825e1be45b24b0b96162d925c2c96d0db12df678f89f102960a7a5bccb691bca1a7c5b8cdef1c090db65b28d0306d91b263648ba096c70ccc606844896bf28645b64b57941e3034502469996321a62579cb1514f1270e1f089c28b3b09142ce4ae996ca013413980f295c30eb456ec5a50b3504ee269813b09b52ae63898a7094d325cc4bb829c94cf25dc35485fc81d704ac096835d07c103a607480eb0d0a0f8233ece0b0cfa37946f74555943225a455d85550539292e4b48ab88e7312cc450463d8cba1ce431e82d494170b342bc82a08c6f1ce431b49fd92d227de50e8a0693a7287c5118a6c93032da42e285da91db05740e146258c4a28123d4cb6d06a62f3c1a8428b886210da0f1c05700d203ca0efc1df03c62dfa0afc0b30e4d055606880d3053505462388b7e80ab0aa45b585750b0e0a2c044805515f223b421d405594aa16142c385750bca2dac02a8151051605542c2857516d6015414582a90f521b34365815f09160a723d4cb6b0fd621c4485815d16cd05565b4815505521b34365815f053a122a0aac7a916d60cfc1548b6902aa058c0448a6714d2260457084a70bfa02e411a841b0e9e13823d4c9d30552055420d8b6b0916129c3d449d396e6022432a45818d0a16023d4c90b02ba2d9a2c0c6b3053d13f65998f7a8517161402a82a916d615d41458b5f0d9a1b2c0af8881053a122a145c4fd0f5216042c389d30a360a2a4e9cb6704e62522145c28b16e5215e428885712932d9c0cf85ee8f532db43d4896891db107c1fe48b790aa2b0c37d47a98f52179419f8a188f532dac36582a90d9a0a742c2857500aa057c5af8a5d09151a5e2aa8a0711aa129a2fcc0a10b9d13f602a85e50b0215d42c385850d2e1ea457688ed02c605745b38ab702ba2d9c5b58b650bf21b1453888b709f923b62c385750b0217945b58b650f521b143f58b6916e62ca40b9819f0ea22d9c42c841f09cd22de3a0863d0dfd22a634982a08f532d9450e8b6511522dac36287a90e5222dc5b586c505520ff421d833e916f2dac3358b7291532dac5b286c50bf21b9a430c15d16cd21765b9853d09a521165b9853d09b51fe62768b728d2f2dac5b286c515ee1a5c2fc86e68d2f2d9457b8aef15ea2dac36287a914ba2dcc34b849f141628723ddc6cd0d960a7234bc2a916d61ca459481770d2e19ac5b4829d0cee02e435484128e7f028405188688e1704645d5811a87a72dac36683d28cdb058c537415194aa01541548b6b0aea16140a88b5f0d9a1b2c14e815f091518263f585f1965e2c122d9c2ed0379122e46c8745116a22dc0de415f8d9a0aa4365829d113905462f2848b02a22d940af44fd96d62d942fc8b6b113a129c37341658d1a227414e415f96d60aa421d86d882b7104c5e8841082a32c4c0a8815b1156057c21a8b6682b705440b28b130552122c21d805516d615a42c085750b0e16140ad88ab0869056e5b3819f02b61f845828861082e104c17680b90dce09dc2f78b6d115213f43fc8a7282bf057c5394561837e2c442b044fd855210ec2fe825b0539056e5b3819f175a09cc05080a30bde2db4455886882a30aa42f2848b087616042ba858702a2056c0448b1305521794245843b16d615d42c38435113a129c14e890b083621c411a80b90bfa260419f415b82ba2d9a0a8c4fd0b6605440ad828b16e5056e046851702b6287c19f45b3855210ec50c833e89fb0aa421d85b3067d059658982a90bca122c21d85810aea161c24f86d1140a282c4738a1f0f7625545b3815102ca25545b3815b011a0a2c5b941658112058c3368a770c120a7c098814d05e9056e39484fd0a121c2c16e829f0262134a0a8cb6b0ad216042ba858702a2059439f885102b61cc42f887288f7715a42c085750b0e21143dd873e908b1794154848b08761b444558a0b143e28144738b13086a2db45b3819f009a14a4342829f0d662df453947bb96e6056c5b18b6116cd1cfe0ad85730182036c26d85090e5105463f087eb02a10e1e0a18387053d1a6e5b5873d0aa5122e02a85e50aea161424580550bca15d42c28af916d60aa43f58b6902a9122e4b4848a87a7064c0c783d316d51a5e5b5866b07f9122e154848f16d2055217eca1f140d05560c7864911be281424f808b816e104a02ac2a90bca2dac2b485810aea161c2c2896901160bf40aa80550fea1f843f58af315da129c5b48abb16da122c2f28b6b12d20bf402a84a711ca2b3a245cb65067e192446f8a1f140a127c34b808902ba122c5b3469794362dac0ab85730b66092c39e865d16e605cc20f84e70f7621342b589df0e7d19b65b6816314e629dc45588ed0cd901562f2896916d6211434b82fd0116179402a8969055215a42c3869b15760a744b486e711de2e5405185ce8d37022c2c385810d2e21745b5808b0b0e15d45b6869b1216023420f485d96da1a6c1458b72908b2d9436c47a996d6067c5b388590dcd1b3e02e826682a305445b4469b96ce067c026852911111a5e04585750b0e1a5c5b5890b01122e2a34bc15d16cd17e642c815d16cd05560aa8af715d2)))) (q (q (ReplayFast.packedGroup 6 0x28ca664c65f0241331e5b28129194933162e28b4c921301a465246c38d8624225a7c2e90b8a2d3a661cb6b10a61b9a660cb6b0fc21b9a65fcecd0c163b3a65ec0b7145532ee1ad8e051c3532e67668a171d9d32de47c8b6a996b0184018811a888f035c50f8447067d32ce219876897c70e946574a2b881a2f8c20747798e5628ac3bc408181020a7a658cb65152e03f450f8ac4995f10045278413015a0a7a1adcb3306b518d6599863486cf2ccc1b348139666204a180cb3306010dbe599836e868b2ccc1a2438d96660e324dccb65018a26e2656cb19131528ce519829e8a632b242988b6c87470e8c655c2d90e5d24de2098411093e0bb449b4ca981be018c39245f596e60ba433980c309a516862d085f4994f0f2c2044ca596ca011c4334ca38e4217a22acc8d50ab117c64ba85f0994305d426f4c9f882e01e42064c9d8b72171c37a4c9b86520a6c44188a088c311841d0845a88072dd44b4840294d7296438d483583e60efc059808e8f9f3bfc78c883506ae21043e784a914d613cc3e886331f363e2427e839d1e5621dc3d7c69d1e151abe704867d0d3e1eba323ca590c2118565b683fb0c2a191c35747f98ff22a2414f4c99943e11a45038968992f2da44388bcd053a1c8428847d39b521f4c6d5494b9d9a252c7674c958a9e3812277ca8909dd324e2d185f49923237c32e892c8a5714ac5648b6c991f28644648a0e98031f5413846978d2e1fcc3dd47478e8e30043804c8d909a216c5c04c8b8cb61ee43d54c8998ee0d7a643ca1f14322552642c191031e1b343244005800a0a82277c7f909dd2fae03d8bea9907026c07f4a5396e6294c29d88a981861372141c8a90505271e5b587eb1849270e04d89c2914b271c4524a5394a62dca640c191033a1cd4386872118b131fe52f803e98fb05dc119482f96d2091c5d28be502ee20bc3d34c7b824e026c0794c7996e605d442e4c778492090c5bf411f8156047a0a0cb7302da050263ac2770ddd31ce5b4824502da2e92638c84b10de1bba557caaf15a22aaa17bcf7705ed31be5b2812717d5054623d815098db1c843824c6b91a6292a634c6cb05f1318e6318b7298cf23742244c6591ba0cc2631c547080d14c62988ab716cd318605b84910819317e5ba8a5518552cce71482771c4d0bae59982eb1782367a175c2eb1b6d2f066d48dab1782365a62ecee51dc625b262dc6c112113166440882098af21c45b540ed843a03b410f4c5583d212d45944c5396d631463a786f8989f2db450c872c984b2dac438875109c10b6e16d872e967f2d9c4288b3e880f2dcc2dd84068c77235431d494d8342253253bcb6508e6013433a400d82aa00320eaca73184a29da0e8c1d503a22dfa626c013001e2dcc44785bb02e60bd204fc29f0b3a027c625c07b17a62fb406742ff89220bfa624cdb30d8e311e6c2868116ce36cc6da89f51b2e19124c7ca1f131d27de16189f6988b25b44fb4c43912e0b0c3a24c4196ce05840ee81be85930b243d34c3995b2124a61acb670f6a1c4c380405385aa242402948a5914a19fa619c5d50c7930be2338b7e985b25c45cd4c2b92d220425e5cdfb04be37f2029c05316d92046589883e901b20444068dfb1bfa37cc6f38bcb1bc930a658a8a70981b28644b48a10980f23945514bff8022005c19482e3091a103241fcb750c9e3084376483d81ae1cc21d4c3a9107d0dc61d4883c86b70d6c1b84343868636da599c2eb1b7120fe599883e87132ccc7be4383870626dc1c48eb490d70e0c75847c587063aba13dc2550f8e1f1433c427784ee2d9c13d886b16c921fe140887e97f717dc6034bb5802a2ffa5cdc1a7176903ee5b2812902aa03ea47ec4bd11f92e164b4818496bb287c6064a4592c22fea4d5c3b7170925360698a4491f723444d548858b8e25322ebc97b10fd0e9e0cb88fa81330e9c3f58099016a2da204cc7eb16d202642eb4671862e221217dcb730b7619c2006c00d05f528a618e8a28948f018c5cd40e581ca2db2457c30f096622ba50bc9450c16252c519425b92fa096a31bc6410c6d242e5238a168d5f1abc5b644d592162daa098cb730262053426a434181460d02162c8ab16ba0b12340c7e50d012fe61d184188fb31f645fc4c2791ca238c14e4c23914e2ad437e4c1b96321baa60bc4b3096a0a6a609c7e10c9d30465898b74927721c43f5893a981f12c45b94c0d943228746028b6c9817229c5b64a29896628a21cecf3b0739301e14e82c90e421f5c38d4c0596ca010c07d4c0385e21bc25ffc88f14512ff652a8b130dd91c6e38787048e0f1c6c3834bfb96321f6c2f846398c720b525fcc68f14cd071e24a845a81af035c0e38b6497ef17dc2ff435786ae20f25facb6b10e223943a78bde9737034c0cc88a282470e0459b855113ea365a08fc11f1736048a5f6c07300ee08825f5cb65013619825f4c8d911be2f3259acf27055f2cd479b82ae97cb2dac010801909ce1cc420d8c1f0b5202ac5b44be190b22eda5efcbcd09c1254e010801916d21674055895297bb29fc7c9468386122d7c3414bd592a62da25e9c07f010a088203dc07b01020882506c7b914192f4624f811e979b1fa43f3829c9387008400f80190b3a270a5e2c043053504d669481351a4d2eee4b6833f14312c7658e86fa8bd72dac2f58bb789ce307c3984bb58bee) (q (ReplayFast.packedGroup 6 0x23fa376c7210e0917865b3873b156e30d22e5c18f1865119e5b58cd7198505960198b6702ca21645b5416582ca07bc0198b6708c32dac3a1873082cb2dd4282850b08c225b40b2858e88c32dd4285850511ba28745b985b906c60edc503445d876e311215bc1ef0e6100ce01986c516d500ce15b8033143a25a419f42b7856e00cc5b586d8856f2dd44b685050a160d8c0b2c5b916e501c66cb8c2e80670adc4b482b7006601c45b58b1314aa2b7c5828b2d164e287436288dd14221d3c4388aab147a2124427861680e31fac5b5403396d61b142f08d0d056e25a415b87f50fe617540f785e116d22c4c52a807109ee1434287850b0dda34bc2e58b6d15f220bc05b8491143a11845b985330a7231cc0b2803305463154194416596d2315c630846708ba134443f40338fea1fcc2ea8b13094e0594616856705da103c219829f0066332c133487f98ee2e92417c7f50fe617546978b6d16d2172c3a781ef09ee143456f887f0cba1f3c5b9882f06a614ec639860b13812be628284f70a1a143c2858a2d16e5178636283b716d2142c2828d1f0b7a178456f82b714aa237445884f70a1e1d3c31880b7092217ec629841b162121fe3f984a710fe30b24cdc5fb0b5117861db82b715f223746978b6d16d201c4282850d0a16315c22e84ad16e62da42de85330a7202dc2f041af835e266a15bc2b716d51d2e3a5872114d50ade5ba83b718ba0adc5ba81ed16d21d3c43886f898bb1414285858f16ea16e45b94c5788b6237424f8a1d142130be59d8d3e90fb197416a46598cba0b2215bcb75076e2dac5b985050a1607bc572858e83d3227443e40718cb201c40f48969076e221a0f4c071076e2dd2038c6590a1614145b98c2f00e22c4c52a8969160901c62828b730cb207a40388b6918ae314a0f4c65903d2315c62941e996e6171c285850f0a1a141461785390a6613dc5b480dd01be31746398ba516d62f1c1248243048e34b415b829a80e301c40f480df193530be5ba85b906c52c465b481ed095a08ec2d4820916210ade15b8c2f16d935164f8829f1a873c7c2168f209a832ad44658aaa9a7f154453281229a3f257468f4d3d8ad628421e7cf1f1e4227c41e78254914b229c4c546598cb22dca141c8a5050534ee219829e9a7322744c546598cb22daa3e1c7c30f920a8232cc6590a0a143c3f58b6901ba037c64d8c5582ba315267bc89d0cfd325644e85d698bb05cc268872f0da5097e6fd825f1bf919665b98b7503de141428583b718b918e632c82f90c720a7262ecb750b72163a5e3c15d0e512cce1db836292f32dd41d68978936f0aac15049b580722f1a3f6c3450f3d0bde79382f68eab28ec4da860f0ea91f464a282a0859f1edc167803b1de91f3e32e80528c330f2c30c464d8fa213ca318c2770e610db664a836c873333dc3e741238fda325409142cf98ba32543f68b33073226dc167864d0c623cd230dcc950fda186a56ac7ed192a2b523cfcc5d0f3d18be64a87ed0c5d208e62e88228a9331742a44365992a0d92314cc5d192a1fb45998628868b32543f683448f0b32543f687848c5b32543f6862c9677325459d4b39992a1fb459c4b37992a1fb459b4381992a0e02086cc95021915463f685508c571fb464a862a8fff1fb43ff400b8fda002c6e68de2895333dc25444f399ee13ca69bcc5d1dd934d63f68dca9a671fb46e44d3198ba3bba697cadf14aa2ad43a78aaa9a5b1d3c55a8a55119614da68fc8dd1a3d2f1e02c87248b332dd42cc8bc70b2134ae0f786e69a4b28743628a069a47011406f80369a4301146544d1f943a1b145654d1d8d8a21221c6cb6d08d225521b7c7ed18ba32541b7879f19f20e32547ccf70fc62a3a3c4c7ed192a374431687890c5e2e262a78de491872d9c0b08b8904bb032c11142578ff20aac528422f914e095c14e82c3045e230a12bc25704ba29c268dc66b083d34665ba836303e20f2a68ac16314e630f43364d139c0e37443c14d11805a0dd2687cab70e862a8a115cab516da14c455b822b16cd34365ba8969110d2c262e28c789363237450446ad8d5a26c45848b049a171e241ad4d0982ee1e9a683cb75162a304a5ebcbd7069934160a780db053d33fe5258b6c99fb033406481c099f7229c668416782ce05643944ae58b7217145728b7499f33adc5cf4cf796e63f8c2e38fe48ffb1fb46e587fc8cfb37d433e426382ee171c4f2425f84c6097c14f47ed9b7e07bc6e0464396d2379c6f9864283df2dac3f681ef16d133d6025835099b7064432e8cda99db33b45b54a3194622db2679c04b030d33c627e8f8899df236446f829c99db107c2734ceb87e2264a672c47319c924060d0890099d328744ca4ce78f1e18d217bc653055e0bda672c04906b12ea620a8ba9082d338e20083a507ed33865b2809d08e62c2a66fcc951a2e29341c04ccf8d8a333a66ec29d14d21d1266dc5d51381334e6698c9599d6035c67648d79bb637bc64a48d191a2235c14e44cb8b7a0e942d2840917e6132a66ccab514f1335e3ee87df053933564c48c371319334e68b810c99a328644c94ccf90b2139a2e0c0a3014226320b2c67f02ca1702126cb73111e0ba41264ccd8eae1c12665c03500d20d4a019c033005a0d4a617c45d185d33262e280b7081e0bb417082e907c233244994cb3815a32ca519c42d13b6) (ReplayFast.packedGroup 6 0x3d26bec59f168935ee2dc858e83bf10cc21481de9af3142c6644d6b9ee61f2a6a7c3a30c3134d61d281010825328e36587bb120a328a699ca3f191d34c6059812099b701740434cb79ba237643c08d4e99272d9c13982170bdd320678c8f2a98871b2c6bb4c2d9ba218b46738b89167123960fb88e4872331dc1cb83908b53008405585a891cb2da414483ea88cf1b1447288e308cd26ce6498da88eab1c8416446c1936629043aa46398d82063c31c424d8026003c126400d802600540064815832606a46164813919e06a462146bf831e1afa3f7c1a90fde32021c1c81307050c06180838289530c0440a437389520dca1b5c4a906d5208e6988822985734c47824c019a623c0a1a1c3431a690bae1758d3486cf38841b34bf59b6a34ca2e3c5c716e524de65b8b6a82b7056c49b495f9ad62daa2a5c54b16e907a64af81e88b9706442e54b0996122dca5d7c18f19b5132e2658b749737238c5fa483583262e6a3ebcc2b16e91d2e3628baf16c91cd63eb874a806f034c01b46c391aa1b0a1d1c0d110690aee15d83a28e0f1cd438348d798022daa228c45116e5187e46b861e9a0b0214682478f808e04a40e9805b010d18d63c786349aef28645654d758e9e35aa6b9c8710e651b3e09486ce9ae302543ba4d2184ee1cc208cc0b102310c4e1898d2081532d9c0cb8888812702a404941998332065c14d4b39967218d26b7cb690b7a08ea690c1991a4135b611a8077047935ae43887d509c1355e20d84e091af355c46b439187221672317c16304390d6e317835a9ad32ad44538a709273250432d89388eab1d545b44d678aa21e026a4ca3f19211e3e3c2854f0f1d331e663840097273524550471180b20a7a0dfc1bf17261c42623cc471a6534de76c8d369a932ad43ab875911a235226b2c5e30ddd358e43886f89aaf355c7024d3b8ace34ea6b0c2e1053d0b7617482dc826f34a409b8d269abf126c5d84d5d91ca238c5fd46bf833a1afa6adca13147a283a0efc1df053d356609481d3010d0c863ab82f911a20c826abc69f1bcd2e7e5cf86349aab02dc144870a9aa723745504395928a0e5431a8771173f28cc3c747d19d9a3b3c4a587d096b334dc5cf8b589aa33b046304d4f8c3e153c7024d4d8b0e15a410e4d4b81ae13826a4c5f71551351e50c88d3140d34fe78f8f211a5f10a42188b7e96672dd42dc8b329a272d1454b4c2f9c3e0d9a45ccb67185e22e46a24d099f221fe47c948a588662292665cb6903da2562664cb6b15be23743a78aa0998727644ef8616996f21c45e686f891272db40268892962f16e414d83cb162d30f646e8a55196d2a966d98d3295432a9461e8aa0954f14c452a8aa690232dd452a88109973167c2cd4bb1877e2ec264dc0ad0866103a2a5c5a50a95324e2e68daa976b0f2c5da829a98c33b5c69b46a385120cda343c6a30d0d317e50c87bb067d0bf644982fd069d315e0f1829e87230e4463b4c518c8a1542624c1f103e60a6a226c49f089a283a622c04f009a1bf235fc6bf13ed30be78f8f211a8a10c421481de976302cc2064237978608da5bec7eb0df12d1e369815e9683087c5d88220967f15446ed4a338aa21e0a35bcf1f1e4227c445244f38d6e13ca3cfc79719721e7a452c9e11465227e684823890ef3c4c431ced71a6e3bfa3fecb1311491f0e4538cd88f13214c66047719b5236ac5a882ab0f85187e6ed861e8e3f07bc0f68b690e272dac4388c508c970d6c6ed8e1b0c3f37945bc8def1a25186e5898b048a1f386c1ad409381261c9a282c417193e2d0205ac0b50ee217ec049829e86db237465b42dd993e0eba036c8710e3d019e4538b1304a500ce5b9803316ca141427b850d0a1e2b7c3378b6b05ba2d9c4aa88dd185e10fc223836d0b722d945b68b67009a1d3c13981bb11120314637806d0c160a7c17080e5029a332420b8b69079621c45a3806711450db65b28b6d16ce013427b850d0a1e2b7c13981bb018a31bc036860b053e039462f8cc916d10b76751803306da1f9417587fd1a6a2dcc29e8d971b3e31246998ddf101a2d945268b6b0a162db429d88dd0a1a315c39d8d170c36376c33e8813102a3ccc2dc8c451e161b1c3a784f70cde3adc68185050a1e2b7c55b89d511623f4452b8a591f061eec5038c87143e360c16e834f0c56192c0218b3f0e26374447e889f1a3218b41e58ef51c0e2d0c68d8f731c421e245be8aff19160d9c1ad881f0f8a3aac2a4861f1d8220946988ed706ae3c0c69b8f171dfe21dc789839d1e4e13f41578f891eee218c7c38f9d151e194c7cb8c5d9f22095c7c94c5795be2dac46e89d516e9311656f850b0a1a00cc5b28b6d188a2daa629c41b10e2107c5b48bc3016e08da622c8dd13aa22c45ba8a5714b21cec61ac7bb18c930ce50f8656985f0e3464386568e271ed4389870893ab29544584739877a1ce2338c06301a619c209ec13d13a9186630c829a982721c45b44037808600da588c0b70e152be63dd8a068caf28fc46e8a0e84f309e423d8c928c77195c31d437f9432234c5084345868a0dbc3cf837f1d4127f63cb879e915b272c580489396da11a41a7487f96ea2c64609484991a62aaa019c0330d8a2daa213cb6b0fd62e620b2cc2713f904ce0568133084e033a019c16514aa23740198b6715be2adc249482f915a224a39dc3b708d2))) (q (q (ReplayFast.packedGroup 6 0x11cc1d883f68faf066c0e6c1cf03991a8e4a6829a8b6f01ac5b68a19114e150c5b9849b05d2307a143c86d0cc909364ae8b1b139233ea11fc5b709420da20a1c8e706122d7c507411996da229c58986fd050e19044408ab8821f0b7c14f40bb849a2dd405d88e7063e0c245b689691746292c5b286cd0d9637246d28b68817709346e984bd01762dd44b487d716d237245b286d88177150c24d806b0286374c08784bd049a1f5c052c49b00d6150c5b480b705121a8c08d81190da6029405d823f039a01842ce4dd385e6374a625c59d18960a7a6d2cb75162636926e9cb691ba637526e5c8591b95375612688109ba709344b48b749b9f2b1c3868a5f08c537361448b68908b2dcc0ba88449b971af4398472382921c8a17bcf1305ed344e55b8a5514e1306e27584e516fd1c8e092872291ab2dd43f08c1a90ef0abc43b8f2689af2db446a84d697fb2ff45ba4cd796fe31dc136822085a3032410d42cb8f7603820a9c3df02a60b441654ab195622aaa505c29f075e017c1ba47d98d961f62169ccef06610b1616982c4834b06945054c1f96da0dd44648943058f0b1c5b6433d86720cec54b424d8a860cf41df8be7183e093436b4c1f867a0edc60f8cd716ca25b436c4cd797ce150c338824d0795307e24d806b1156150c5b68ac71432370c1748b7292b71d0c2f5416982d2090234dcb6905122fc21d3c1f1074d0cf6455833d0bca1a6c473830916da2b1c50c872d12b62d941d186d70552335c50789108d370cf42f28bf31a26216436286d912ce25ac34d873d09ce307c1798b689a27344c1748b729a270cf46e5849b0a8601ac1ba8b651b922fcc3a1833b06722da40a18d130bd619d404d83af0beb2dcc2dc85f49a27035c6894dcb893601ac455854316da2b1c50c8dc305d22dca6e4c06b05121a4a6e1cdc316d9371e43686ee9a272dcc5b285d917e6177c19c833b1a262a5c2d683e102d613a4422433d867a12c45b94dc58e862eda19ec33d06c616e45b94dc386ea23244a1872c97bb2f747c84d1396ca0cec1bd8d1286932d941a485211a25120604d80fc85a311fc168848092b7239c184895a9b83309c5084c4b8136312a52dcb730b72296a66bcb6d186e25ac161855709ad329e0f685bd08112ffe0f881f30dad2fc65b485bb02ea08d25b8c85119ae1cc2292cdd916e2143a13cc52504f124ee2de8ca6867b0cf42588b72867b1d0c5f886c50d9a1b2c19e8b6d17fe1fac5b2806b061222ac2a1849b1276106c3778b13110209dc5b98673086a0e2c17487f906fa0dd25ffcb6500d62da41448692867b2fc419e86c516ca150c1d186d7068f2dcc2dc824c867b0d1c50c806b12d222ac2a1849b16e60ba464788c906ea244419e8abd0e59050e092814306e9047e093811e97e30d1c5f8834709f231ac5b689690d0624ea5f8cb6510b21b7439887f502c924ee035854316e616e449d4b118fd622045f8493b96e617d424d82e90e160dd405683ae80df2d940aa829b011e01bc5a483e10cc11a4e24d8b10868f0d1c2588b72868f0d1c5b286c511562c4c52a8ab714f229c40b1893b14aa2c4c1a38b65143a25a4455854303da055c5ff86930c122dcc17d85bb12a613ba49dc93b16d12ffe03585bd0d4602dc5ff86d2823306940d1829b0da60462505c1a305350d1e1db834716da11a42f2831f038d0d1e18f85e512d22b1c06a8b131432234c4e88347076e123422d434791560f7c1a38cc89297214c4a2c6c50e61206675b881f10323b34767894b1d8a25143e28a0b1b7f38141b34217842e07f42044dbd920a257a6ddcab511962aa26dcc96712d636de17c8d529b6b013423480f69b672d946818cde98173b6c411462999ce1a7c61642cf8c520b3a3c2cc2d0f0a302a33dc67b1d45302e34f8ce68dfb302c37e4903914e240a6d8cb6704e617ba6d7cd5d154136b62bc8afb13652cc643882770ddd21e6188873a895706ac12a439596da28bc31f84aa859b2db46f28b691d8231841ca82cd15fd1f1e1f787c70cc91216438874f09091bce5208b3110f21bca1b9c98b132a0e841b94da78ace0a7a6d2c881107d0dce211876886c30dcc1b0448590a6347222fc45f0909368e2d38b190b3135e61db8d7895c307b45704da1964622b262dc65d18b535f617689a3082d35e6248808a915b1a544564cc984a60a1c4c941df885a077a5f7c49f0115071e06a81c6938321ac76248b3808e06ea3bac47118ed16860fb877484fb09f42d048218ba618621fdc3fb1166196c4e0403380662dca29fc905104100ce6bc8cc900662fbc5b58da10a7d30262d18d7c8a2330242884da19a5a2cca6cec6df0c4514fe664803311922dac29f8ab50e9e351c5558d9b8d9a1b2c2fb49cb800e2e02349c6931396265262ac19f18a9022e2de808a9b331c3c5384033806633220f4ca3f190a158c44081e9053936560fa83f89a6303446984d93818a0a7a1c6cb6d06220e321c5c0d718dd0dae1b5838a9b232dac3f088530c45363e5b58ca312bd36361d186710ba50e567518b6d18c234dc7668ecf072a1e5a5f8cb130be12de62dc8d1907991f065bc850e8f7f1efc3e08b80898f25e45f884c68b232fc42c84d8b94ae07a20ffc27303fe19d26c4c10d0c89361e76d8c009af70edc6bd44c7875a131a6c0c1770bd11d5646d85d5123a1d526bfc04d08d2) (ReplayFast.packedGroup 6 0x2db46968b6a8e7f2dac2f2873f05360aa462f476d87462d9239fc5e516d6232452586cb01ae1b34699844d0b0a161c0d48897161e2dcc4c980a31966057c19d47399a5a2daa359c5e50b6d1aa62c385bf08420cea33bc2ed116a28aa291cb6516d61f84482866d083e2194377827710ce03142918b448cdb05dc111466996d6257c2708b690836107c05b80c1047516fe059800c8677015414d42a799821bbc3658904851719a458242238fc20a74440870f0a7d06e65b28273008e19d2078c6c501ae2d941398b4916560a7a040c0010b0a15a42ba85870bca17642ef8bf312d21ce445580ef01e219dc15e82b9162606e4040898b01462d0411182a701462d04111852912d20a2c4b48b6b0db10a2e5b282730b7e0a2a153c0a312d22dac0f1833e85172d941f08661088d088e5b5804d00962d942ce868d16d21fac54741e38d8a035c5668b64810314a44558b6b143a287c50c8a1b142621ec5b2833b04e6020404d85bf053e01a407b80d7138e2d94139808101360a7c03480f701ae14a41cd83970b0225a458985c10d521b9c0f1873f04460a2c5b48b6b122e106c05b823a85171c6426a876d083619b41538a7f05162dfa354cb650102026c2e080a304e614a45b5829f0b0201a41cb839b01ee035c3fb8b6b19aa1aec139852916d6135427089170376241446186b30bfa1aa46258b688fef078c11189cb0dce2dac26a884d0eda21d43fb866c939706ec48b8875139606f24e3c9690fea1fcc3f586490c4a2da424f8b4c8b7f09740b085090b7e088a3fbc29917011cfe5b58871138e135438c41e3840e31dc0e18c2516d102065b2827316922d0457481e301011aee43788750cc91a660bb87ac8607199467541b98cee1ce445582bd057203c407780010b0a15d42c38bf30fee287c50c8a1b037225a434c8b65009a2dac3f0852906061b3406b87bb0d96220438787490e361a5c0bb8a89083e1cfa181c9690d322dac3f08b1306061b9c2848751122e09dc42580af10ea19d426e80a309de29fc35d41b992d21a645b2804d162614a400081b88fef2dac2f2896900021fdc4b487390cee2c4c15e88ab04a6264c4c580ef14be1c3c5398b1316d61f844b48a5f160a269c38781910d1e00042c2857517e606f421984ef0d2d1fde3dd833e8e7f0f846b246bb8d763352181c9690d322dac3f086e7086a2dec2c080af120a0c0c34780b919aa10cc4d48410886b2dac3f086e716c209dc06241b996d61f8452a8d150a3629cc21a8af303721c3c54882770f761cc2057cb6b09c2348420d887116d202bc33a807d04751a5e17a81770a7d19de2c2873901de37142ba8b6b0bca00045b68a1912d21a5c6e981bd11560f5c33b8cad0d961eec36688c9089a103405c80b716d22dac3a48871192e1fdc37746778e7216140778dc50aea2dac2f285870ad200045b68a1912d21a5c6e986c516ca1b2c3dd86cd115609cc464844d081a02e405b8b690e4221c433b8aef15ce14fc39f862e9ba731ac5b64dc58bca2db42db47398b0a2fcc39c8017002a2db41f688a116e53696139859d189605842b94739962617944b48b6b1432229c2db86d911920cfc5b2844d01ae09cc39f8b2b0b0a15d45f98b730e720b9c28384d309ba030c2824cff91ce0c3c67f40fb808605542398a1d16ba03ec1f082c119c520464088b74871f25a41c78b7494ef09dc428885314ee2d9a278cb6d156a13c230acb6d119218526bbcb6508e62d4a039c07f00e6104a357cdd90c8637d43574b4b91a62d2a6b5c01f003202b420084129ad30b9c0de4d63884202b409380ce9613171420c492186523312315c2e9193d187e5b38b6516da01345a9892086b7334c3f28d9f154a376c315861f06b512ce5b982e709662c226a7c5c5111631545904d0b85ce3312547c9051ac518ce7cd8633151d32a65ba89690c9d272e4ec8d2f13be272a59ccde7167106fe0df8b6691070a6c4418ca8996f345c5268b3a946b12f46b448ef92d623ba235c46b146930b65ba843b0c9d2ec6258885c96a32d443638b6697132d94050827314ed2c7619f8a0f11b21eea55ccd0316ca345c5268c2c84bb058412e81c28aa3286c58e435b99a61f946cf8aa50c8a154465b8dd10c5a0d6c5c48d0a928b07bc26a483f85da134a25ac83505390d1e6b58f98814b2404294851e813302941848b6d063e239c04c8a4b16ea1a0c4ae80e1093e150c5b983470b720ba45d886d681772db456386fc8133035c36586cd01762dcc25e80a506122db450c88e7096212d45ba86d712d22c4c4538ac70c322ae404c8cc88177029418f80bb12d2050c18488e716da286445382c7122102ee05280bb06461b145b28b750a860d1c6a748118b76102230ccb7516261862392c8c91aed1866440864e871f25b44b48ca6870b0e3c1c2409381260a6a2dbc95d1a65024e62481550125125642c894486ef034c39242f3958e2db2052c5b70c322dd46d280a5143a1b144b4833e814b12540358b751626150c5b982e906ea0ddc4b482f3097a12cc41f80a485e70bcc4088b689b4b18645b28dc916d22dd44b488109b1b0f8454b4ccb96ca09cc6bf4c1f83da37925afc5491049186630c8b6510b22dcc66586c51b8918662db80bb0a8619c46c683a3068e18620b4c59d02d109e62ec82788b632da40f685b1049208ea58dc5a50142)) (q (ReplayFast.packedGroup 6 0x10c40ef888102a62d1429984e309b613740bb82ed04d6088a0a9c14716ca03f4585826f1a5e14cc0ed84e30abe0ce40a941df8866051c5b2804107c2077c14f8b0b136a016418b8153010d0cbe5b580af0d8a2d94020808100fa161406b858712d2009c455828b195a028c0af89010aea06f409280c704e60f8a0dfc29b05520154677844d1965031e5b586c516ca1b2c36687e11102122c1118ca302ee2e9420f80c7019621940df428b92d22dac05786c516ca1b2c06b86cd16e601f40a4802711561f8404085850aea161c2df83e707be0f5c585812700aa0a6c44080410516122c07a890518e90a2e5278b65083621c420f8b6902da02dc1f08b5b057e127c32f8059053e100467085b316da2b6423640af8bca11d450f8d9116ca2dac3f086e7010215d42c38a1916da01341978b1912d22db41458027115636445b587e10dce09dc5b2804d0cea028c4c68b6100fa02042c285750b0e17642ef843516f6077c0de81251372055402a874f015d11d619f8968865f240428b875101a21a1433483e10bc50a2e6c88b65009a009c16085290102161c2df890116d61f84373843504ee29dc04e861c84ff01442c285750bca1aa4209849f01c109664b486d881cf0274585407d8bca25d451f8b6b01ce2c746c8828b0fc209644328027065e17944ba8a3f16d6039c58e8a1f1b222d941458b6d009a1f8412c8865010215d42c380d71756055413f862501e601544a480a300fa02245338ba4865f287c5b28b6d009a14a43f0832f11561eec4f785d6865f09fc18c89170d0a26e2073c28b16da09642f28d9116ca2dac6428975004e22ac3f080810b0a15d42c385d90bbe2fcc0ce874909c2352c377827708ea287c5e78cad0cc622044ba88ab143e2f3c65680a3065e0aa40268a450e4e039c480829b020e0dda23acb730fc21d246a581a916ca2db402685291aca1a8c6518c72851709642f28b6b190a28fc4ba802711561f8424b88c90da2288450a856305161d24377884b018622043878475157e30a2145c8c91156175c3dd42598bca05245b58a3f12ea009c455828b092e23243688a21142a1814464887510de30644ba87e104b217a2302c5d70f750a2e2f28d9108362dac60c88710cda2d9401380810b0a15d42c38b6d05161acc073860516e51ace6c88b65009a05544ba86b3143e195a359cd91152d0a2e2f28d9116ca2db4026808116d6106c60c88710cda055451f8975163a287c54b85e516d63644438841b12ea28fc58e8a1f16ca18145b942598f2a096441d84750515039e0268b6901ce0cbc2d0890105360ddc0828d81046918165b6804d0a52009c2ba85870bb2177c5f986050d470f8407581250d0a141c26e466d96d22d942f28a3f12ea2dac3f085750b0e0aa402a8b1d024e02ac50f823b046a01f40448a1916162db442b883c8c3b0f840408055053e0554652420d815608d20a4c02717e62dcc29d8673029217d41748b190c3a25d46c8820d11562dac3f085850aea161c2ec85df093603ac33680ad0832273403f842116d633444c98b6d143e01343a78b0b01ae02ba336c49b0102015414f852300ba34c230ec20d010216142ba849b16e60ba46af8c9f0c39077e21881de8c3b0154291c6d70d4508366c88b6482431874614870f0875030e58a88811609014605680b30675009e5b580810b0a15d42f285d90bbe2fcc6c8820d11ce141c06189691632356c01385e5041a239c5b580c31b222d943f085850aea161c0268051055201540568121143e148c20d8871183208ec3fb80ae824311245b940519b222d941d183ec804f2db450c8d33191e292c2268a430d661b2c06b86cd16da2c644b488e716ca1f840138cfb11022dcc58281210d961b344408b6d114e286458c8969017202dc5b48871194601444098cc905da2afc561860f129d04862098121105222142188b451026138c33684508d671db439f452396d607a45b2812707fa0a9c070827f093e01cc07942a796ca049c4b480d70d961eec5858881113a01fc24540c3841a36445b285850ad2161c4e5820d0a2e141c27d88e70bca36445b28b6b010216142b485750b0e17642ef8bf30d660a8c0128029004e25a450c8a4b089a0a9c44b86cb110222fc24582ed07ba0f4426984dd0e96030c67142a796d634cc3658d9116ca0a9c094822316e605dc5278caf09b613a429146b38d6625a24e5cb6d08e6272c04e842107ed272e02a85bf07d91ce66428b10801b02cc00645239b222d945b582a707c2148c3658434854f36445b587e110ce0afc13b841b054d1ace2c285750b0e1acc2df829b143201542268d6a841b36445b2820d0e722e1a106c20d0bca25a46c88b65190e0cfc06b80810b0a161c5b98449053602cc047444996d617944b4833f0d961614154805519de1eec224844d19660472393c0b30e4d1fde5b586cd0d9622044b485850aea0aa402a87bb010a2274245420d96d617944b48d9116ca321c19f86cb01ae1b343fb804d0a521f842ba858717e6068410687f70bca36445b281a112d2321c19f80d71146161446c844d11b22dac36580d70d9a36445b28c87163225a402687e111022274582874516e632b444280a3016e04145b480fd0e9e2cc2106c9050446328c0bb8ba5041a272c5b2827710a203f401980c502760f824e5c41f0ddd230e46b8b688fef) (ReplayFast.packedGroup 6 0x15a42ba8587001a028407d821f1ac601541108b69016e054a07dc1df16ca03ec57384730ad2009c5b38585021202141fb88ab1a2504262c381df16ca00340138b670b0a2dac2f285d90bbe2fcc02a83ed04422da41218245049201bc12e8011057a1cbc58d81390b3a2f24084417b96ca0af41608155053e0f840bd425d87da2d94239815505363014021812d07c2179c160835884432dac5b988af02aa0a6c0218583084d03ee0ef8b650ad202044b4858716d608042b980a101da022c5828b1281172d94050858516d617942ec85df0fea1fcc3f58cef16d21684122806f048e01541f681e901160f5c20081010a423392045c5850b4211cc4b4856901160fdc22682bd01f60a6a100c7e11721077e2f28b6b04b106fe50f833e82a72dac42887e1084e219420d823a82932f9413b8bd2823726d414f403580722dba016c035005a046a063cb6b0d8a1b7424a87f50d11027e024859c8103020404f80c682432dac3f58b690b0a15d42c38d710536015404482471749031e5b587f30fea2bb42f2825919de2d9409085e516d609645b289690142031c0ef820104da06fc44e87448243129c3dd82a30187321413f409f810225a40138b6702a62d9404f88d9018e02840ef820104da2c4c0df889d0e89027e09086e704ee2d9404085850b0e05240aa809f012e057a04fc081004e2d9c5b5829b0e6e009c5b3812112d22dac2f2873101862a1404f8b6d18bd06fe4b485850aea17642ef8bf305da0a040df848b16e6034c211841d020226542998b5d09a602f41f0420192d223640138b670aea26144c3844d0e8a19dc05b842716d1077e4b485e511b22d940138b670b0a15d40ef8281037e122c069809f07a22db44ff8a19191e241c39541df92d223640c98b650b0a15a4409874516da22ac239809f0d520fda063cb6b12d223645b2802716ce15a42c3827710a22a145a481df16d6009c5b38a8504ee25a42f288d9032606a45b28a190b6e323c44b8813120e031c04f82c683bf2db4239809f0cea01240df87451156338a0dfc96911b206a414088b5018d054e5b588590c4505260138b670242135420d85690aea161c5b5805501121cdc398885117da21c411a4121804e2d9c5b586c50d961eec39e80c38e0a05dc1548b650102009c5b385750b0e2dac1d1829b018609dc1008b3d0ddd030e5b280a1013e373c5b6409f96ca11cc02186748103009c5b385850ad2161c5b58bf3002a000400b80810186048400b8011000225a40138b670b0a15a42c38b6b0bca17642ef8bf30fc21fd43f987eb094e1cf43dd8b691576139c67f8b6d04ee2164542872f169208845b2806f08e62c6c1aa81390092027a090c4d50d8a035c36587bb16ca1cf46e786ef16da09dc4288a8507da19845a48b7305b60f82061c41b004e00044b485850aea161c5b585e517e6030c08486cd0d9620dc41c8c59160a05dc4058235016e2da2084cb67010233fc39782e716e5030e0008aed1306030a040cb130101030e19f86cd0d9614fc0bb841e810322ac15e82f314e1009e5b585e5004e0962037c245048e0e441c9839b053d009e0618b6d01022d9403780270ad2161c02a809b175901be0378b6507460fb2037c06f07462402037cb65010205542f280c316da2d94026852900de161c013856904e609745f5829f0d0a287c07285850aea319c0de82e116e501be0138b6504e6030c5b680810b0a15a42c38019003a0154037815503420c5c4da40f196da14a400c801b19e5030e46980270ad2161c5b585e512d22e8c5b282730186009c2f28b6b12d22e8c5b282730b0a15a42ba858701422d2407880d71656286422681091432125a084ccaf16e503c62f28969140e2862061c5cf1626286452588a70146334450782530d9a1b2c5a08d4d052222041a0816314e61a8414782990a9a030c4f18085085a03c2061ca19092d02461d1852280fb22cc14f40278bca2dac048852916da25a40138a5d14be317a013c02711560244295852916da23244b48b1518521c540848091162a020401388ab00fa14ac2f2852916da23245b580c316ca25a43f08b7314f230a438b870f02c613d427d8bbd0b0a15d45f980c70546010406989b50242096c24582ed08421fe426e4121853a1eec2b186e7093e09dc6578cfd038202fc26d410994323322063c5850aea2dac13f86a909161eea061cb6d17462bd409040af82ea0a241204091815e054c4f789e913da287c5b586c516ca1b2c06b86cd16e6052401388ab0fc202042c28587163228641458b6d009a09ac5b580af0d8a2d940a98a1916da01344f789e913da287c36580d70d9a2dcc0a4802711561f842c285750b0e02440d083170d0a21ec1bb81bf024e0f8408481050186031c44289e103bd06fe5b2804d152d02460a98a1f16d602bc3628b650d9a02042c28575037e0cbc048829b05520a9a197c0af01022dac3628b6500aa0e8c14d426b931a028c34a815f161606fc4808127062e030c43d8377142e04240828885095d077e50b84ae837f2dac3628b6501ae02042c2858702be2c2c14d812700a9054e5b580af0d96035c5b9807d004e22ac04085850b0e25a458c828b195a264c051815f037e02042c285e5015e035c2c38b6b12d2009c455828b195a028c0af89011632264c3628b650d961b345b985750bb2177c5f98041065e))))) (q (q (q (ReplayFast.packedGroup 6 0x25a42c285750b0e04e446e805116da2dac2f286c516ca161c2ba8585004e2d9c0068b73018e0e8c13b838b00aa0fb406b89690ad22fcc6ad80fb143e0424090829f05c206f428280e509ea137207dcd5b0d8a09dc1c5883316ce21345b986cb0d9a1cdc5078a4302a603ec639415394861b145b283a316e61b2c06b86cd02a62d9c39b80fa82a72da405b80cf162d04e62138b6918e602dc6628b5b05da106c3778af70fe6129c677889d0e8904865b28049025203da084c277003631cc5a480a3150a20cc418884d10b61b2c3668737162622043f78b050f76129444e8ad319aa122c64588a48013002407dc2f115b21ab45554051804e2d9c5b586cb0d9a232402840cf8bf61c4441440c796d61b145b280d70fc2235c4328b690836107c05b80c382da2d6a040c35b0a1d01461788abd187100364b4802716ce2dac2f2800d00a22db404088c90d9601fe5b68a1916262b1c67d806702310146063805105ce2dca028c5e516d6030c03f825916ca19c42c2857500a2033c46e80e0819f127c51f8412818f1794061807f0b0a15d463281bc818701fc5b585850aea1b3436580fb0242031c05185e516d609645b280c3024e01fc33885850b0e02b408487f7019d048658881bc818703ec2f280c7004e2d9c2c2858700aa2dac3f580d7014609645b2867102be030c14d410981ae057c14d82e716e503ee2f28b6b018e028c013825916ca19c42c285750b0e2da42d080fb053600045b58b670f7608cc0bb86b081f72da414485750b0e01540b7820c818f01fc2f28b6b12d2161407d8001024217940138b6701f601fc5b58bf312d216142ba8587021204e40ce85fd0172054c19f80c71ad22dca0a9c69b16e504e62f28bf3004e2d9c5b5857501f6042426a807f0b0a04e464281bd05ce2dca09cc001053a1e6411941218fea1fcc3f587bb0c9218945f78b68821300043dd823302ee2dcc173885c81f700342f28b6b04b22d94338810900fe16142ba858707460a6c1548055024e026c4a98b730892031c02880cf08261fdc24f88dd01c1031e0f489ef02a501fe2f28b6b04b22d9433880fb00fe015409080fb00fe028c2f28b6b17e6009c5b3825916ca25a42c285750b0e04e4455814701de1dcc4f089df13b62c4c562817b00021b3425380c682f7271c26a817b10da21cc5b9885d0ae205ac14f83f109de000c56084cd14dd05ee63c8b6882732fcc2c2817a8243025414d40fb8bca2dac5f9802716ce09645b289690b0a15a42ba85870bb2177c07d8121040204e40e58bab02f62dac07789c7028e2dac19f8a1f16e621740b5874303bd072e5b5833f143e13e412c8b6502f6051c07781cb16e621742b8816b01d6256c33041cb96ca254c0e54201804e2d9c07d85e516d609645b28671021213542ba858705360154042807910e22f520efcb6b0e6205240be829e839716ac1f08b8c82f70c3c39782e716e504e60008b6b0fc221441e98b1909aa157414e868f0b2e1c5c05c83d9100220145ea412181a2057a084c5e516d62fcc12c8b650b0a161c3f5812116d235c42f640fb8bca2dac12c8b650ce216142ba85870d9a035c0af80fb0fd6129c4a98001067503ee2f285870b0a009c5b38b6b01ae057c12c8b650ce215d407d80d716ca049c04280790cc22f5413b842681f7015414d80c780021eec0618c7d0d61030e00087bb0e42297c462400d96d600345b6808b01861b343658880818703ec05080c300aa00345b680fb0ce2031c152829b115e2dca063c00d16da022c0638881018601540068b6d01f611cc0458af7004e2d9c2b4858716d61d041e9873104ee2d2433a817b0092338a061c10901f602740068b6d0ce21084239808b0b0a15a45b585e507ee0af444088df018504260068b6d004e2d9c0458af709aa13e44b4858716d6179419f89850bfa02e45b9887117e103ee0068b6d16ca031e0138b6701162bdc5b5885908c100360138b6716d6003405180a1061500360068af7004e2d9c5b58587021221c424784d50d962202006c5e5004e2d9c4b48b6b0e6e031c5b288c90ad215d42c3800d02c603ec5b482890d6202dc0e5870b089a2862084c95916e503b651f846e813f3ca4157408b804e2d9c006856902c61c5c2c3809f01162dac04f87eb16d217940138b67001a15a40b1870d0fea33bc2c38717021225a42c285750bb2177c3628b5716c60cfc24f80b714560bb4076874511561cdc2ad8b8f133600b403789d281db18f414e408b96ca02841af80ed0115027e5b585870ad2009c5b3800d02c61c5c084870d12d216142f285d90bbe2fcc0ef821f01da027c5b585870ad2009c5b3800d02c61c5c0848426813f2da4123806f00aa188c122824704922d940bd85a108e60fdc1f6825d00021cbc62f8139013e29b20efc02716ce00342b481630e2e2dac2c3810901422d94362846082a7299c324410984ee2a1410e400d83be2d94050800c8103286419f400d801a2db40ef8b65010225a40138b670ad2161c5b585e50e6e2b1c0848b6d16ce2b1c5b587370fc2214415a886516c22c5410083d30e0221d4365877d18b2233c44c8a7b052a130c50a8c4f0526283a084cb950e0211e43208109094e1cc437786cb0efa3162084cb6d12d2009c5b385e5119e226412d8a19141e0b1c48340fb91ae2e54213400d83be2d94040802716ce) (q (ReplayFast.packedGroup 6 0x14c45b68bd70a6205f41a745f39566217c5138b0d0df517b646e88f889d31c5c3bd432f865e2dd208ac0bf038500a608a80290535138e31f8c2281d703ac27184e91689179e6778a3f1259178e14e8a8d0725154e5b587430aa517264e78b728b7f268437645b19f12210c31945ab982a1c0a222c445143e2c722d0c5c5164116465b38b6d008a11342c087188b0f035406b8a048b072dcc29d84b10ce515f61d2840108310cde20d8871066e2da22bcc87117bd0a5614a8b668aeb0b0c62f452f8b7214ba2b8c1a1062e28922b4c46513fd157e455838c8177190405d455d83da15ca2adc7cd136e2d422a6c29d116a337220ec5f711610cbe52a832e88230b8420e84108a7f2d9c0cd8db08a6f2204683452195b213d228ac5b9074a293a288cb7512de186227ccb7512c21862193c32713690cbe58a832e89eb17dc6a044ef80b60afa26cc327148d133629483ed08c1131e5ba89690c3112965b68529009a1a1224bcb6d14321bf224ac98d0cfe028c07a42b591ba14da11bc2b515fd08d611b8234890b236c6c5447f96ea16442ca447996ce1cf437f447784ee1d9a23acb750962179459940e796ca0f84073829e88df2dcc17487f088c3066c516407199a601c2091cad502462d9a22acb6502aa31ba227c98f11560d3a226cb67008a0312224c54f0af22da221ac4b116e50d0e1a18da905d60bbc6c28d83177e36aa0f5ca1f08fd02d60f580b481b32e5c06c443196622daa214c9631885108e1638778843f12c410f41a5834a220a040cb37010110865478b6a8817372c5b543f792762dd20ffc1ff16c90f8e5bc8b7487bf246c3aa43d9832618e218fcbb116e5050e18f814287a3257439243b3994e2dd21d5cdb516c90e6e4a58b6a87271d3462d427d88ee09f21c8cd7f16c90e2e2638b7486ef1b141c5435b9b2a2dd21aacd7b16e90d263ea8484868335d45b5433b8a522a9a19ccb750a2a163a197cb750dea30ec32741df83be2daa192cb0316e905261d9814886172da4288875a85ff2edc5b542f383d635c216fc32312990b6e00e801916a10ad6011801f16a10abe2e2840e854f28d417d4295809a222206cc75905f21d5c1618bb281532d945b380a901b20a6a149c2ed116a33145b9429198e22daa147c28f16d60c445b6832708aa113c19285131a5a226a147c8e716d62b643a78aa0814f2954067402b822a00ac053428b816e0bfa140ca551a0d09fe4468b6684db22ac15e85c884d72dac3a18b7081172dc45b5407180e2022a12ecb6716da14a40268473030e0c240628b87057a2402128cb7309ba2ee426c422190ea242a10fc0090b762b8210ecb7d16d5083632e8ad908d9080629487a8824304845b94079810a01e412041e987c209445a241df89ce307427041cb83de1fac3f0822516d105f655b8ab516ce05ee0268b6c82bf2d9c42c87370be5054e5898ca88293025c2d0413996e6223c090c2df18c5042e00b8011079616f42064109893e124450440cf956a17fa063caa50d8e311a049c75116d5022e6cb8b671b061b1c62840559152134a028c5330a722d12006cb69001a007c625402796e60ba4529400d96d2167414f8573017a2e92004c02716ce00245b085e512d22dac39b85850ad215d42c3825916ca00343fa87f30fd6271c169862516d2127c05b8413029201545b98b69016e0e8c63982e7162e0554067400d8bca2dac12c8b65004e2d9c0048b61074625a419f8a19143e1cdc2c285690aea161c2ec85df17e61354373857d083621c420f8b6902ee189c05b8055047616c41198b7316ca2db41f6806f16260914121800d1156014408b80ef07c21674024817d06a217042f3808b027226a4348408b885206f2028cb6d07da2d940aa829b06920422006cb6d07da29b44508bc4801301445b6800d16e601445b680c7012617940138b6716d61b145b286cb01ae1b344b485850aea161c2ec85df17e60154085800916d2220404581210536010c09c823302ee2e940a9812900b226d413385090816134a0a9c17716da2dcc2ce813b09ea14cc3ba8684827333bc0f4412196d61b2c366888116d200043dd84a704661c1c0bb8ba502422c4c5b586c516ca035c001804902520fbc54b8a1f132622ac45041218b3a045e15c82da801328fc5b586cb0d9a1cdc3f5842710e2213446e8d5b0011042e5b586c516ca1b2c3668d7116222da2049c5e511ce0c3c18b8b6b0d8a2d942c2810b01260aa40f4410b96d61b145b2805507460fb2063c05116da2dac3628b65001a01541d183ed17e617942c38575004e2d9c4b4805116da031c00681210bb2177c24f8b6b0d961b3439b810b0fd6109c3f78cef1ab62134004410b8d961b344408ba709122db45b986c516ca2da4639813902ee08d45d28285022e042c124806f18ee179c33785330e46136c14f817f02a504e61198cef0271054e024808682732b64458412196d61b145b283a316e601445b680c709122e9c0068055004e2d9c36589690aea161c2ec85df083621c420f8afd0b622da40bb824300de179c11987bb19de000421f829b0213010c1a840fb8f960eaa006c2ab0042007c00c8b6b0d96035c36286cd004e2d9c006873712d215d42c38c6f04ee109c30388f7083605dc377832b15ee1fcc2538a0d19de20ba063cb7316d61b145b286cb01ae1b340138b670e6e) (ReplayFast.packedGroup 6 0x1b2007c00f112a055a328cead0ca1163e4b689690b1d251e2d6859f0a8925162f28a0485a3036c168493b8e0628cc09a89b2913314f465045d79132175a45dcb67033614a445d49319f222a0c7c947738a521dca315c5b90c5523de65f8ba08f93302c47b87c8922f08643768d8492170ba42e2849b1979208e6cb88228ab7156c51949079b0e1f9447bccf91d81015e02b8d1091d32a6454a8a8b056923564b4896d0a5d102e0ce81a70fea102a2bfcb6508ca15fa467c41b09cd13be09484ee8d032da405b895917862b8a10cc681154a2fd45e083908423084410c80f487333bd47c1839884e31f541384569814215a2466cce716a228ca462cd671976143c460c54f107122de5528a75021922ce5198a750e0509465b9853b04a122a655a8dc2913f2dd42dc83a50a961cc4609894491371eec19f8a1f0aea1b645b68b650a5236c4026871902c219d404d8580907b352441e469b96d2225434d489380d61e9a05dc0bb16d922362dc82e91abd1f1e4e487bf0f8d22161d287308bb707d42ed4883874a16e4624877890f32dd42dc854a87630ec439848738f02190a127c285049e02ac11d47318b7607b43bc449d893a1cc2435c2c30db121962f280e08deb127c51f86f490bb229c50c872c90af179433e4849947e25dc502483d8546324441dc49f162d20e66f28a32906714f43eb482f91ba2302086c10d154a2fd45e08d889047202c6cf8bf50dda36146c448178d862cfc3638d848b2b1ffc2ca48079542146c1158aaa86cb202c1b247e59dba30023e4cedd10451f1676d8c2a8f0721ac76346fb8f8a1bea1b3ce0706cd143e703850e86870d0c6ef42eb85d637723c0c2eb1bbd002e175800a8247048c3c0470382461e0a361c1231bb51a0666986808af3334c3f2410d821a1a0200ac0150f911536677854c885315e45b54307919210a210ec74f0439071e18381c68983067c26046a182e21c0a33ec3a10d41054e0a98b748a231b145a54467963e22da204c1a70a210f662338b6a872706441ec428185022dd2009c3b900250c9e2048b7481bf037c1934301919a0e4a063c6c31a06384466987e505d6345c4028a4d018e201c40b83010faa30bc33e812304e23612413c8c915951b0e3628e1110a612a475186c31a2e04343f282eb102e1f543734817900e205a361c8531a2e04343f28c470dda1cdc37384e70fbe1f743d087a30e6e155c361841c903b179443c4595901a165240bc301102e30ba2cac5950601205e6ef864290271d3c31f480b821a1f9233ecddf1bb619f2308ca550c21118625884608953384425488130016201c405880d1bba374468b810d11ae311a409c2eb19a61f9231ecb691bce153c31e480b9bce2da4005854f101d201e0058ddf1019201668b8a4d06c9200660b8b728b5716ac5b34723984e2aaa1a6cc550b4100b60168cb5036d04c6098872306991f2644788a08b5f16bc65c462d8c5a1f223a3c74716cd1ff63308a3101f10876438821c8fef019413347ef877a28a23e4c62916710fc61f883f3141d1f0e06d85728d43119435044f381822d6a07dc0fb09e51ea614f83e100b2099a3ccc96907811e5e45588a707190b065b382c10a52364a201cb7505e2100a3cacda91b560b6c3e48c5c8ef72d64630426984d2332223bcb73096611da3bcc5a50a891dd64ae86568a8b102400484b10b3512866308d3719f21e5a0e3c469038d0da6250854506d10b965b982e518c5181e0f7841b100e181a384c1a7031e06745b5874f0f7615e22d5c5ab0e111dce18885e50a3d1db647488f112611d6e4a3847d0f51004e00a8013168d13062608bc68eab2dac3628be08ea305dc320cc0f14b511e65b38193031e2b1c32084788e97035c270469594c6298454d8af8882f100414f8695082d092e413824b16d11d0678f89d91e4117f61d285fc8e7f2b7c29e8aa08e7b2dd44b088d485af2d9c55b82d68b6313f42d845db96d216ec2ed4731851a0da22aec1610ab909b65b6826d11251cbe094804701fd1cae23a8b728abf1ff4589855e8e4f049c641455f8abe262a342cb6d009a14a423483110d091bb66cb86c70dd916563578c2e881316545f98408850f2da41858873050d1c96299853916fd1c5624f870a8e231f9c666407180e21e0a387c75913ed15de25e85c70aee0c92383c84f10be2e02382c01700222dd425c83cc8a03239c29885010bfd1c0e0bb866b0f4d1c0628284dc8dfb127c21f8b5716150e9e25d83a68df7205c40e8cf91d891bd62dc8be28dbb382460f8df28c971c7c6698c470c962d945268d850db9042e24d80b705c6042a322c2d91956051c0de439199a6191213fc39116d9075e0eb87b283fb07f40fc827e8ddb367c55246dd8e3e345c68181228d670b0c64746ad9c2230ba354c4bd154612c45b9464b83da384432546a3900e20243d346a1851e23fa24ac993143e125234ac2e116e51a465ea889e8bf3028c2fc468995be14f439b87aa8ce71ef45b3466f937626fc497447798aa0a6a22cc0d704e6116423b466d8f760cca334c95d132519266ae8bf68c7f2b646a9463d9be6382231cca7d15022e021a7c8d3019d021655a834e80ef01dc04284128c672c4c4e8455b8fa6156a313c3af06e9188e58987c2893312645bf461d956a2122302cae5193917f62dc8adc8a5f14bc5ba434f82fa))) (q (q (ReplayFast.packedGroup 6 0x11fc14480d709de204c258819b0292036403184b911920aa40fa81670dea0cb225cc4b30535123605b8289119228640ac8bbb067e0384084896b12ce1c5468580631b7a1a6a23fcb6d11de229c5918a19156a17dc4c1826888cf2db423386cb0d9a254a233c34116d1118e5ee89310ad509f6293827c8877373434043ef92220b1a0accb7302b207bc3ea895882b32d9436288530dcd055e14d85d302b2055a002c7cd0fa600121ddc49f091a03821cccf0b105a209478b803b1dea241a13dc6030e8209ea19ccbdd12622e0219ac4bb02cd0cbe3a78ad915410cb607086cd0d6509ee3df827a83cf3adc4e081e683a70ebc0e9829e86430edc1dd8886862723746ad430d81a620ec2c342cb9d5a3b043bd42bf8cf61fb2152c84b1b8d092e6fe824b1bf50846011802111ed06ae0d581ad0fa106d60d981b50fa1081600c801b11ed07fe563846283fb0fbc34741f996e62dd437584b70b8e04ea0f3cd870cf6241a054c0a916ea1e6c3c8865d0bd210ec14041e196ea1f84197415396ea1f8452a815283b321745b64005800a2d42054c0a916ce2adc428871707a907260fc8568833302a40cc41859442119a0b5c8010999036628a82bf024e0f840b58832818f12c426640a981b202a406381ed16d103665b688d3156a125c0e288a714321cb4489890f01b2296452b87bb06fd03665b687910c39031e05480c716ca11a402681fe818f02a45b280c703c20814274804d01b214a40fe40d981522d940638b73030a16e452380d9097a295468c40d996ca02a40638185148e079c102875316e603640f881f3111e0f8a0dcc855156615420c2c1e1040a13a45b2804d03fe0cd40fe40d991ba25a406c8d5b0309031e0548b65009a031c23481fe818f031c751821111d2076430e8d9b0681031e5b980a916ca06e425884b9018e291c62441b996e607240dc852908c106e65b281c9148e02a45b985b9009a06e468c41d983b21d5c54e86b3058615d448f81a70641084655a88dd0422296452b87bb18be03844928db8842336ec2c78893124a1aca0e4c0a916ca031c338830f1891031e5b2804d0422031c4ae895b03fd031e7858b65009a06e47e88fa3018e1a7c68185791a2e201445b87810dba1ab437d8f3311ba07bc3258eab0f061f240e48a5914ae1eec070890f125224947678eb71b7236dc760868718c22b6c7b9839883932d940638d030af2345c40288b70f021b7435686fb0c963aac3c187c91e163e8c46e804d0cbe0724298832d15523dcc7668d590f1631741cc421191ba1d0c68786471aa6295c49282ca83932d9402681fc8373184406c853103f9036652a88dd15522a8c49189250ac603620cccb6710a21c5c55b83d4815302a432d41858d560612054c81b16e625643848b7306722db45b287d50152237402687910682035c0e485f70c7e14a40cd88d50ce21184474830f1162066414e8835123e283c50f896e83331e6c38d40a98ee62d9419c8b6d16e60134591865f08d20c4c334873b0b720edc248819901522d9406a846916e61e94108847e81530d040e48a0113e617dc05482f901b222742d989931316229405181b881532374687830d16ca11a4551853101510666186831301aa0a943ec8597111e066457580b902ce20a23b9c77306722e245b6481b96ce214438b8ab707a913a655b84e88ee72d9c4288ab70e2e0f52334c53d09621dca2c7c1d9180d0ce619c8b7286ab2864334433986aa206c55a88d30b72163c4368ab50b72163c46988a70672260c5548925191d21b64778b93132a17dc49180d88b1f234c0ec81c915762a8c25e858e90370d5450c88dd156a2354647891f121e249448181c51a8e20d43658c6909e91d4e425886d10361d4a45ec6cb11792126365884889d321443a184e8867312f452a83388f4b2954522468f8d1e258c580435586aa34b23b9c19b0ee50d5655a8355097a232c1db852f0f4a2aa20e6cd6d03991ac61a486c516e61e844298b690b7605d449586b086ff0b0c1bf49a19ace16c2250c4a11dfd26166cf88b6925707bc399478b922624ac4c243d596ce1e2c1ea4995956a17dc551498f8e862ac24c2cecf13091f064e087c0920f3aac4834987967e359a4c2ceb71aa1241e3c1890693072c8c4b582c30bee36624bbc3ed0a3d132e0f684ca824b04940a3841492df2d9c5b2888911220a6a03cc0791385256e5ec8c3292a71d3c29048c7841209022d4cb69003216a22ebc8c70bad08061008b6c84cf00c40308266846f1c0c6738ea316da27f411b836e91872d945b6804d0a52129462b83508fcb25a4582411582c204523e2cb691bce153c5cf46438c861abc46b8dd08f83361c54987e48a4b153c29246358d8e2cfc3638e110c6a235c3e08de71bde16c62a78cba87333e0c3e283991e2e00ec4158f2b06ae0e742d846359ba223122dacb670d8e38446c1863511862ae22d6c5b50b5a2dfa4a7c49f0922323a240cb65024e120234ec69d1e163c4a11dc41b10e208ea4a6c401074210623d4c0d30f5114de29b8b749297127c51f80b70bf5007e010801f003209dc428885918962d92449c7571545112e473849f08962812221c8e7143e110c50341d383a6017c04347fd8cbe224a31acb65149a340c68b8e1116ce1b1c6c18ab90c6a235c6f34415881e2f9c20a46e181461b843fe406d8e6e) (ReplayFast.packedGroup 6 0x2c4c5b48491016e10244b483a1076a0ca414582a30c0e129c2b38cf688132da405b84911a160a2c4cd44078c9e25a2145cb69016e260414543d58d8a25a469e43c5915619fa06fc49105da0a4c49086b501bd0f0e52a85d5156e30e21c9c8810fc904de09b862c85af1cdc3aa428b8da60a2a0d9cb690a9e379c6e88d0116ca1f1467389bd0e0624ec0d98620832f05b40cb41c996ce1cdc56c89d50392238446d85d5094e08cc38686f90efa0b5a1b7cad914aa237455b849286d70dac1c989a114ca048a15fceb7057e0dba1d6cf83108d0e4e2d8836a87132cd404f89f10f3e1ec21b5cde51bde2da465d8dad11890d962bc891686ab2dd44be876e8693345c5268122863f26fc66e430b94ae1fea17dc6530452087c1b541ab9e2606ac43140b1821a29d405842e59d6e207c33d86fa854f1f2c7cc42a587123e2a143c4fd108509f678c8f2c84e33c5c41642579e2e3cb2127c7ff101d002e005880c84833f3c3f142359f9e1932114cfd10fc5087e7e8864c843b226c5b341ff88ce2dca0fec9c50f8d07e63ea82a4839b333c5b541c988162daa00ac3bd002906a60ce81a90b7d06962ec827c8333132c5ba4197846a2da20b5c5c3093905661278b6882af176c5b44153843a2daa091c0d9024504e60f884c08243064c204411f91c20e4a076c7c103cd036610c86c281630d9455240ab8a9220aa007c8130156003c06c85e503c102a61808db2801f03640f0800f09622dca007c0ed023e02ac0078797164602c406c8b730a7a05d42dd8ab5080e0bec09d82ed12a202a40ba853d0f2e0a244658a3f024201ac56c893914321f5c1558998824311b449a8a9504ae3362054c6b1015103b600780ab01da2dca08fc0ab001e2db40768b72801f003c0f080d8801f2d9c08f8ac7114e1c5c591800f097a29c2007cb670e2e214408f8ac7114e2c8c05880ab01b22dcc29e82a70e8608a437f804f02420eb44b283c5078636840d28a511a2a003a090cb67158e214438b822908f203640f6871716462dcc29e82a7158e229c1fc81ff1102254410f81fc823f047c06c8b7512c21f84443411f96da207405540ed81b219a40f040b18156036405885e503c102c606c8b6901622dd4597873c816302ac5b980b101da1e5c3348b6d11962ad45b68b2316d21f5406c895d14321f640c283d106aa076466486cd127e184c143871d02a503b65b4811f16ce1c5c428847901b21f6458880ec823f02ac40e8b6c816302ac05888c9023d02c65b980b101b202ac3cb866916da2ad45b680d514320f4462286c50afd02c65b48b670e2e214406c80ab023e11e456384b101aa1f64588881d0162125a08fc81d16d903b65b984b1166602aa058c1c912f102ae05880ab069e234c3a78a5714b22a843dd87a303bd02ae0ac80ed02ae2dcc0ba82df00d60a2405584b1024204e4419811f068102ae0ab828901da01ac0ac8b7302ea14f406c8b750fc22c544ba81f9106602ac24d870a82af1d3c0b586cb0d9a2da443887d50162061406c8ab511a61cd42fb8bfb14d22abc45f8aab0f3a2b5c18586c102ae183a0b5c34116d103b606c80b102d61b3436588c901da14820b5c0b11192036451f8849066603b45ba816b16e612c429e840703be0bb43d087a308d905ae05880d911922124076895f16d1047e06b811e82b302c45b388510e2e11e446987430e8e1e343c3841d0fbe22f20abca15141d054e53488fb053902c60588812827301ac5b4828916e604e45b4817511c904e609c8b6916e6054c0ba85bb0a8e065c0fa81cc82a72dcc44782e5053502c606c81e116da19c45b9853d096205640cd80b100d6054c0ac8b6d01620c240cd85290faa21c43848d5d0e9e0d24377816a82a72da40ba85bb051204841728895039902c65b9815916da12c4338853d01b228fc46e88490162054c0ac80d911ba212451f81990a322a7417c87570eb215344b98445048102c65b4840702ea16ec176813b01da02c4000882f186a1e6c3ee8a6a81632da414485bb02ea066c29e869b112a02ac05881cd02ae114a120c8ab12a903b648287910f2603b20ccc7d502a62db40ac88dd033614a41cd851902d621c4377416b81b228fc13b895d0cae161c50f88510c3d054e5b980d9096223744248a3f0a7a054c358819882a7054c12080d90faa2374424839b015205aa120cb69080e0bb4417416b947e1cd424784a3105d05660ac8b6911ae2d9a0accb6701322dcc29e84b1080e036451f82ed16ce1c5c4288ab707aa20ba0a9ca99153e24b445a82f881b724bc618893280b7016c41940d982a609c45b68b7308fe0564409867102d602dc1448dc9096605d42e2853d01b212c418f8d91112a1a6c422813b05da02a412080db07c20d0441780d717a111fe06c896910260364004828084e30364696416b96d2235c06c8a5502d6341c4be897f16d20be46c7416b82b211fc5b3881304e22dcc33883a7074605aa23fc0d91a5a2db2233c29f05c21c02138c0d90fc2204c0048d0c81b32dcc21d827101b10cb65b68a190c29085e2ad8ce681b32dcc06c881316ea12c42dc8b67033605643388b670a522dd46d882950796085a06ccb7516da232c06c83b7074a2eec366847e81b32dcc06c8b75102612c42dc836284af250c4a0878f04ad03662338b75102617945b68b7316ce0564464848d0d9a)) (q (ReplayFast.packedGroup 6 0x6745b4815f16e62d9419d8b69016e057c5b985bb16ca214c3a78ad903da26ac36288cf0792354c1078544867710ec00189ab169d06765b28d1e82bf2dd40af8b6b12c2221c3f987f517fa2c940ce432984761a420cecb650e9e29544b08a1d0be61b146e0819d06432ab45688722862b2dd44bd8a5d06490c06227898c85ef236464a41c98ee21e120afc15f187a2dd20b2c8db11c221c45fd83df000502c6058836482bf0bdc5b98b6b16ea2d940a9815f02ca36445ba41658876000a0afcb69016e2dd45898a550c0a029c5b282e912d2221c3fa87f302be0724362816482bf1fcc24d8b1316ca2d9c0af88590bc215ec33f889d094e1af42e541c9969e0ee424d80b703910bde5b98b7516ca2dac17b86c50f12000c0a9843a85ef242c5b487eb0e262d9216ecad90ff90b6e24d806b0612189a16ac53d05d20c24035849b05ba0dd2166c5f503fd00ee785803b044d029e05382cd16ea2d940f68b6903de1c4a166cb6d1a5a2daa01fc721007d0b265ba82c90de1029e5b580a716ea2db4696405b803a016a057c0b70b8a02ba164cc3f0dd50a9658986a4826f345c16d8136832b2dd43ed8b150e6a30b20a2c9f516cd033e0ed8194814f2d9416480a716da2d945178145156a229c1ca88cb019e17945b58b730b720a944498a87121a1b141bf42c996da229c55a8395145e05145b588cb0d7e1444435890d0eae13d2152cb6d145e229c25e8a55054a164c34685a712d6262a053cb6d019e0a2c1a780a717e621e45b9428b897a295443c8b72819f2d941648b73019e0a2c5b683b708ea23f41a7428b94aa2db45178ab511a60a2a067c2c916e60e2c1668a5516da234c06742cd96e612c42fe42c996da2d945b58b730d8a2ad4469845d11fa0b24297889315461c3a164c6c518d50a965b68a2f14ae296414e88d109c50a2e5b688a712d22c4c13440d99b0a03646e8836a800b2bec00240a78012234c05342839dfe0bda02dc01900b509ee17485b909bd092e6e88d83043237645b38123070232ec57d8dd1118a32ec002c449000908b6789820510c5081e42c874305fd072635a8d230699018603081b6833b28ec52086c507e61c1c437876681bb37444f88d43119a004e1258bcb079d000e5b5800316ea2d940098b6d060203740d98053033a1d2429041b391960cba06ecb650026000c5b68b7515b21d3c4658d5316e616e4258847506c625b4692401396ca004c68f40db865e238449b40138e9e004a029c5e510d5004e0e48f0b00062dd475b8dd11a020d946ec857905d61abc6cb8b65040e179470889ab0db23ccc2ca8c2f12ce25ac36282e516e616e411686f9039a139c0f78b671b0a09dc427885f0ef214a41c88ef51ee61524009893717d20c0432e82d50f9e3e0c4328ea31a2e036c36a8a4308c63aac1cc89071a5203741ab822710820e746788f9b04520d8410f86531f2e2b6428d82c91f0e1a8c06288031eee37941668dfd00a5004e78585791ba20bac1b28b650392081c70885950d5e30bc172800316ea26ac5b985b9045a1be40f787791dea15246ec8de71bde2da42a78cbb03ce09c47b98eb71b2e17940e68d8507222d9c00983711e660e7429486c509ce217c42786d9186e17642ef89b10a36118c68b8c73050e06cc45c82cb1dfe3c4c59a8f77054a3e6c1148361043e194c7cb8f831f0d08b60018b7516e616e45b281c9040e179436c896b186e26ac5f9841b10e22da462980b703da204411d85a9040608243628ad911ba26c427f851b129615842e5841c840f07240018b7516ca2dcc25885b913560d8a0e4cad90e9e354a097cdbf11820d9a08fc7210655037e457888281bb19e413d8ad30f55036e68b88c506d634a46938135025e26ca05ac7b7057e1ec2029cf0b1dfe3c4c59a809f13e2350c3d88b51057d004e6e8822704ae3c7c79089f11e2627844d980131dfd00b61658efe80271f14165400396ca2dac0168a5516ca2dac009811f0006096458980b503de1fd43f984a70baa25c4242889d102a2dcc1768052816b2dac5b2874f0df22dac0098b6504b22da458987e50b8e196c3a78ad9064202dc2488c5302ee1eb4116866f16261f942e38ad9081a0bb406d405396d2171405b849118e60abc5158d3b0cfd004e5b58b65002600b63f58a5516261f94593887114aa1d3c50e88dd0be60ad468e8aad109e0f52009cb6916d61d3c56c8b6504b22c4c6968a5516da0c540098b6b1a5a2db45b282590e9e295418a8b1316d22b6420d802d03de1fd43f988370cce17540e4852915562ab45598b730b8a31cc62a85a90516258424286bb094e19740298baf0c1608041e28352805b2dac05a8b6b0e9e34b45b68ad916ca2dcc0e4833b162629543f285c708360964203802d0d8a154a016cb6903da124419080b70d8a15146b78631041200b468f899a816b1d3c56c8d52802710240f787f50fe6199c1e185d516ce2dcc2e28c730026258424284a70d7a197416a8053175e1d9c13086e3073e0804141401392d22da405b8259092210243fa8a550e9e1fcc33383c316ce31542e28d2d16da2b6419d85d503de1b143b382770026129c40a8677016e124458980de80272da405b849116ce315463982a30cba0d3419487ab0d22037400980b5040e180206fc89d102a19fc17680df114a103a204c74f0df10a2e0f78c730836) (ReplayFast.packedGroup 6 0x107a080c0b716d6106c20f823b02da255c1f0843d053d03a650f846918cd023e5b58969011e0a02073ca1f08d20cfa047cb6d020214a40268b6b0fc22dcc4b484b7163217146c880e700121d3c56c88dd06de295451c82911556052405b881d06261aac074830f062e1474286889502d61514047827716f605041fe84e101ae1b2c090822302ee136c09d8655030605fc4dc828502a1023e5b587e119821bbc06b8d1b011e0fb2074cb6b0fc21d3c1488a5515b223745558969163228e45b68b73096e039c0808149103a0c4c3558aad03720dbc294804d0b8a3644074827702f209dc5b58d9110ea20c45c08c99052e059a0bcc3fd09c2035c3658121044605dc0f68b730b8a15141078ba481d32dac5b689690fc22dcc25b881d016e0a44294804d163217146c880e719821bbc06b86cb0d9a106c43a8b81052e0a7405181ed0476107c060817716b6088c37e80e90241059e33a80a3053905265b5874f14aa2b6446e8aab155a1f8414881b912d22c64110819d06061e5c1f84121913a122c3a28073092a10b4090414196d6106c4188d1b0476107c225815509e50486176814107c104065b3836e81cf2dac073874f0c7d039e5b9810116ea12c42dd816716da11cc5b581490242179407381ef0fba1f7c4088cef07b60fa41f28b8707da141c28b8173066a04ec1f081e106622fbc07040e796e62dd40a48121096216ec5b6847316d6039c187831707da141c28b889502e60cd4408813b07c20fa453b81e10dcd039e5ba8b73029204842ef84b10b7606945b6804d08e62dac5c384a504020af41f283d707ce24041938a7703ea22543738155136a1b1407a8b0b01ce09bc09680eb02da136c0bc872503d210da0f0c0d70d8a2c2a090cb7509622db42cc835b07ca0fb45c3410192d22dac3f0816702422dac3a78b6b0b8a0dbc46e8ad9037236440f080b70201048609083790f762dac660896916da29dc1f383dd170e0c6422580b70ed10ace5b5835316c1059e5b58b670e6e18fc5b9816716ea2d9c0a48b6d15b22374457808a82cf2d9c5b587e116c218444b483d30d961cc429b415b96d60194069833681172dac3a785bb10a222c452c8a570f76022c0ef8d2b1a36279a080c41116ce2db44578b6b0fc211cc00484b102922404080831707da22540b38d1b07c20b02080cb6716da22bc48081a5096214a40268473014a14e4299837f16d60a4413b826f0dde34d408088750912056c5bf82b30eb50dfe38c80c50cea02742c042c183be035c6b2427592020b020f0cb6b0e620782017c02f06e909861f086e081730ab413082750cbe02e441441e594aa3502043c1e5010d0df650c89750f76209a128c8d9192908b65a9858082832dcc0b6814105ea03340db41ad887e03da0d5c1ab035a08b2087c7f916e62794128816d021d0de652f840486e31b34365864880e7198c07b8a1f00e5095e0948370845b3c2c77a822704ae08b435b437180920df466d436b87da16021b3c88d17690116494804483573bd448389fb1dea089c12b81ab04a90d166c4834486a71b2c36682f084f705cc13d434f96da25a46e7855700fd09f6640869d04f9097e47a88eb141d05660ac8378813f365c6c2809f16cd085e06e8877042206d412f8216869b26f457f8d4510ed0d1e77a802d1e2606c2025cb67009607940dd42bf91ba290c070409f966a027c78f8f2113e21ec44f089b3057d0d0e1ec8d2482d30b5c1a140238046006c0f682890b7a02dc0b44345930e16c441c850e84bf0844102825e83633bd40d8433b8b7a02dc5c7432f8ca212820d8c33b03620cba016ceb700590cee77a8b3509560cbe75b838883af075c3d3430198aa0ec2037c59d00de33d201fc5f7007d0bee7cb82d4807f2f3401f42e59ba20a0c12542d79046202c4c242419f3a0902114cf9d04510b567ce865285973e6c114403d9f3600f2163cf791f0d09c62a48270814f029c5b682c70846313c5648888857f0d1415f428385060daa14ecb010601036606c8b66851722cc03841f983f22daa00ac01100290a0e0588816840f0e0c17241d1985e1654172419d960e2c94582416595ae1bca0afc2d716d504d651f8cef140904ce0bb85c881b735844a6407794b21c84388400382be000c5b2871f05162dcc2dc83a50ef217b45b54073964634e2029cf831ef23e1c7ce834705f5011649387a68007000c5b5403f807e0a72001c00316ca0674362820680072dac1a6833b16e6057c2dc8b67033a029c5b2834f1c220d4c4d5800301b63ccc36c8a1d11ba1b1468b896712d626c408482f90e7e0bfc2f5884f10be118c02985df117614a40cd85d90bba22e416a8045096207fa029cb6500a60672022cf0b1dea34042bc8d8504321e046e886af185e16541728549104a3adc5b389f516e6057c2dc8f83014e04d40568afb193e01cc03b838101b2104c173813303ce10bc0e8822703760e7402283a91ee631244208cf1015e3e6c6f2822914660d84673821f05960a0a06dcb73033a2d941a7847500a71d3c19788db01b5000e5b2800315b221c438987e70fd205940298751032619621a9cb6502be1b141a78b7315b21d3c1a98a1d1aa61c7c46a833e86a711d46a9434f833a054c5b2434d96d6347c5b2433b8676067206dc0db16d505960b2832e86772d945b587d510a61b146b9419d96d6)))) (q (q (q (ReplayFast.packedGroup 6 0x2bc42e38589146e105c2168cfa805f01a4017405f89362dcc174814d00ae007400d800302ca055c5778af1165a2c9c61088dd02a6017c505837516da0e1403480fd16ce2dcc00484610a56076207ec93d0bf223745b5800316ce09cc5b7815b143e111c50884ef01fa28f420d87070e65056e00180f301fe056c5d1415396e60ba40a688dd00ae2dac001816516ce09cc5738aef15e230843a7815310e217b43a882b509c21d2c0228009096214c41d1812916de03dc658851f0146287c453890104da283a0a6cb6b02ae2dcc17485c702d219042c184b114a605dc14f814d06ea1d3c43882dc82d32dac57785ec82cf07cc001809500aa15b45a4416596d618445b5809918422dac5778737173221c426a86cb06da1d440b2832b0ebe31b46134165964e2cb45788b6b18422e6442d873710e22bbc1b6816516da1d4426a86cb091e2b9c55e832b0ebe31b452441658ea221c439b8003103a0cac2618d5a819303243e1415b81aa000a0abcb73165e0ba400185c7012e055c0ad8277084d055e5b3827302ca16340ab416585d2126c64f415b8006025c5b98b2f05d2171c0ad858d02ad056e24d8c9e82af15bc5e98bed09361052007c00f16d504c61048ba4813b33c404e4121893e251204bcb6b012e2da43ea80730e9e1c242478520812f2dac04b80730365025e5b5874f012e01cc5b581df0d961b342904111811e2d3a084c6cd147e23243dd8a69116a283c47884ae820303b467c8d8681a3177c2a0823e81871b3431b4097812e2dcc061888516e5030e5b58c1900e62b6430e8a5914ae1eec46488ef143213d408482a308362dac43880b702ae16ec1e58b1703ee0344061409796e6025c29d84b116e616ec20d80730bea126c05b815b0d260ba423783cb00ba27ac2be895d164633ea04bcb6b183201cc46480971092148451f86cd041a26bc368409796e612c45b58073076e179433e8da312ba22b443a886f030a025a04ec2cb13ba027204bc8a712ba232451f824d19a211f418189c503fa2b4c55f82b10c720fea045c28d06d101ce0398b6b102501ce5b5811116d6025c5b487d516da022c026874f00e604044b683bf077a2f9c1db89010686237446b848f08621c244af81f9062617bc06b81630242287c5078a43164617dc5fd889d14e60ad424a82990c2d04865b685290e3203144dc822d0a1a0fb4044813082232dd44b4828082030e94039409796d6025c5ba89690501027617d8168812f2dcc2dd84b100e625b45b5874f16da237404b8111062e143444a83cb0552346c3f881df05da20d43dd409791ba01cc4b68b6b024210fc5b6847108f61d3c5b983bd0202022c1df8901012e26ac04e85bb096214a402681ed04e606ec6498db1018a1204133875d042a0a7c28585df0cc20b8409589ac82432dac3a78b7300e60ef4080808b077e240404b8b6d0a5212940398b6b16da26ac045804d04e626e2080c5bb02aa07d4090409d96d601cc4d588dd0b7612c404e896d012e2db4045874f0fc216141de8b190b1a0a441df83b7120202941898033115604840808a1f0d2a283c4c982b5170a290c14b861682432dac06b81551a36077a080cb6b16da14a4026874f094a0d444dc810104ee1bba04ec3a500e5025e04b8b6b001e022c0398be702cd025e0908b7481172dac5b3808b16ea25a4159887e81172d9c0398ad911ba235c5b48b73077e0ef4045408f89360ef45b985830c8203ac0b983cb02aa1fda042c689134901ce5b5808f16d21f54247870900e62dd4178819480e72dac0478b6910e21f543a78709091e07e40ef88d716ce10c45b6804d02d62dcc03980850faa21c43a7874b0e6a2c8c6d783711aba2fec1618ad7106a227424a849b0b72330c6be408596d6023c5b488710e9e077c3ea86ef02d62db42398a7707ce02141b8407396d6023c5b488710faa1d3c37788550e12123c0fc81df11ae2d9c218839b16da01340b5809716e612c429d87d510e21d3c3a58735164635742fb8bfb06420b0c44e883500e612541768b83013a160c24d85b90bea141204ec1650cc900ee01d8140812f2dac0478b6911ae05ac43887d516da1bbc2188a77013a025c12e41799bca2da443184a1042206d40e4416b96d62b643a78d53011e2da45b588d70faa1d3c5b68b67009a21c4377827702d6239c5ed85130a3a14340628b6b0e121f5424784030682035c46b8b67009a21c43a786ef04ee0e6c5b9873517f60b0c242883505da16e40de84dd198e053c1f0807282d72dcc5b5800f011e2da41a080d716da235c5b3804d10e21d3c3ea86ef10aa09dc0fc8709091e2b6446e839b0c7e1cd45fd85f700020d54190816b16460b0c44e8485106a125403982ed170616e40de88a513be15ac0d7416b96da2d9c0268b8704020f1c4848d7704e905a610f8360829338440b48643185e2dac483863516761b64681408f96d6023c3a7863e826f3a8c75b89fb1a2e3bd45b683470c5a04dc1a6408f96d6003c5b6808f16e62dd425885bb0292059c1b183b30a36324a0b3cb2311ba2b645b5874f10a22adc4588717061629643dd826b1a5621f432e8ced0eca1a620a4c08f016e237456c8b6b16e62dd42dd8b6710a21cdc5918717156e22c41858a590f7634ac5c7820f064d05064fd8f0b0355048658c8b6b12d21f84159864e818702dc5b5841b0186) (ReplayFast.packedGroup 6 0xed4001868505b228642ab863b054a3034452899d1751059614f89c30f2e10cc06f411f800602dc24880d5028207bc1da80170022222c1398b7512d232a437584bd16e6171c2d082e7114210644d388ab07ae19fc2e08cd104fd03fe0188b75162501664be897f14022414270403180622dcc23a8969025d00c60b38b69000617940a0873b16da07b4018896712d61e6456c8905097a1872018c5e5000605042de809703da0edc3cb891501fe23fc50f80d508be19f41398993158a0894018800303da0edc2f2814111fe02dc2488011002e12fc3bb81651a9e2dca018c03102ca047c1b14031816e124406a83b7111616f41398d790bf620a45ad8433053e01640188285051a011c14d85d111d9059e5b480030342059c24880b71a9e2dca0b3c00316d207b40cf81a10bca222c2e9877702820edc47f8165800611a45b68465143e25740338b130d4e2db44698633132d05065b98475062234b45b6413594ba186a091c12308ea2dca091c13516d2048c001888b08ed01f6139819b0bba01f209ac969025d048e26c8002821b2dd42eb88c9147e30341be83070d9a1fcc27c40df99f605ec24a408d96d61b143658a0313e6179406b8b73000604bc5b48731011a2d9c03f83110e750236589855f0f2e028c12989931996265c3198b6c80c323843668a0702ce05a40c9818f0d9a0be42f5863f0322063c36688e1140e287c0c982f9159e317c06083a305fe018404688e10ed621f2046cf8316e606440c786cd026a23845028a0703263ccc17c82a3159e317c50d80c101323a8c17f8f73109a118c09780df1d6e345c6818a4d001e384412589fb0952374440582eb1b06043435781231032064c0c782f90d9a0bfc6d9808d1e163bd40f3827102820d5c1ce884102d607143b0809d068e05944388ad9091e379440487b282d71b340c9818f05f2238443e416988762dca0b3cb6d143105966e88216825f2c4c012812e80c32d9c030804d18f5056e68b8a4d0161055e2d1859f090e12620a9ca57116105361058660810b1cdc1508a0d0cb60214195414591ba2b6461a8a59116104be3f58a38811b3744046412792d20a9202ac09b009a167c1098b7f0a5a06dc02a81db03020a7c15c8358823f12c45b9408996e612c404440ff886a16ba07ec12b181216b42a2406d80da0cb2002c987000903ee5b485bb18e503e602786db090103d6453899081b31abc0e840c196ea1fac0128969059102ce13b8273016502f606080bd0435003e0078002817304346cb86c7068902ce5cc8b66811b00140a2812e80d311ac232806881130d7426e408191220fb2002cdd11b7e0014097406996da229c134406196ce066c019405f87562d4c35c405596ce09cc0238061152d00f65b38529009a06da01ac09b024e03e2019cb6704e62db40268529052a03141b581ba8057293466f8d1705ca02040078d96804b3084247870905e22c4c0128c211951009601288dc80532dac3a78428804b2bbc01288f916d500960158b6d004a20740014025806600ac0128ae715e22cbc61085c7006a00241b78f73000601cc6e88d1710160bac6c2810d0d5e2dcc5b68e1103a230bc5b3804d04e62dac5268f331d463adc7858f830db2340c5c48db301b23bd40f3827102820d5c1ce8cf1108e00a406b84470cea00f40fd8c251b6100f62a28213184a36c2014cea3000601cc68b8d851b6638445268d0301b227ec5b68b6717123bd47b9804d04e62dac13c8b7309620e8c6e88f0b1f0631bc02f81ed03e237941f684cd1b2e21c43a7817909c23c4c01e887116ce14a40268273014607ec14e8db1036e240400082e7005100f6595866101ea0154684812b087e062c0c482651a7e027c4ee8f9705f600f41b08ad901f602e43db82370f61017e0018b6704e631bc5c48529009a2dac13c8b7309620e8c2a285af00aa028c1098db10a7e25240db809312020fb400082e710e2309414e80298f7606f44f0802880ab2d9c2948003009a2dcc595866101ea014421f81ff00aa03141738900806b2bbc1b6403395de2bc45968b2718420ef41df8d5b16d600cc04485ec8067000c0158af116d62cbc4d5805f006a356c2c48585077e2db45738aef165a2c9c61088f900d22d9c6d88273009a14a40b0815d06ee25dc1e583ed006615c44da859111560a7c21f8cb1020a0492044c90116ce01a65b58b99191a2b4c4c7405f96d63084438874f09c100d61de800301ae05545b5800300562db45778c2111f221c461284d508b221842f7402b9a5a2daa014c5cd023d00965778b73004a14ec1b640258936171c5b98b2f05d2000c04b816500be00945b38aef15e201a40158b7305d2162420680b316e612ec001804711ce09cc4478029060a0c6c5b58b6d174617e407a8035088500ae26983a30112000c5b3804711ce09cc2fc802b011a035c22b86c901e623245038a2316ed0236001804704e600ac09480fe81132db4182808d029901a602f816516ce055c5b98b2f05d22b9c57785c7011212ec2c4840d00d22db4059830481130a7c4738003012e09cc5b982e909ba134c0ff84ed0b1a0efc2b780fd16da0c24182808d011208ac2ff414d8a020a52015c44316de2daa012c00316ce09cc5b9805502c2059c2b6858b0ae6223c01580cb004a070207ec1d50bf218ba034c157053e2dcc59782e915ce)) (q (ReplayFast.packedGroup 6 0xc258800900c902965b5801f0f760942032c7f301162adc440870d046601a4306817704c613b427284eb174a090c2ce81510109007e0188b6b002e01fc5b38737014a16ec0f680650b522f9420d801f09aa15bc3fa87f3169e0b4a032c03116d6005c03f8b670e6e029403280e111b902965b587eb012f21c42704065893e0c240f6853b0b7612c407d83af147e249c4948b4f05d202dc29a84150652019402e8d0504f60f2a03fc003006209cc5b58969002e16ec258807f0612050c191868316da127c4f4830101ae229c367869509e2188c2e780f9021d01fe62a801705be0f2c018801705be00242dd808b18aa2dac4b481ed0962166c1798947169e168c14d812f0fde03ec455807f143e195a03fc12f00fe28646a385f911a62ad462281e280ff2db425280f10a52013414f815906a1019e04b80028063000c00b800900620edc5a781c716da0f4202cc96916da373c563812700ce2a3408c4017802e00341b78b66802f2dac00b874f16da2b640f240178006005c0f6896911ba0e8c12c80b700b231541b78b6680b30fb41b7812f1a5a2d9c07d82730a520134028830d07c20e8c6378a97087e1ea458b4051894a0b84072843f0829005e46e8051051a106c1998a3f12ea283c50f856316c6321444085b716da016403f8003012e09e406b897503da16ec25882a90fe61d243778277014a04b407584db0a6631dc00b8c0919122e940d48b66814b2a5c05d86610086151404a83bd053501fe2a6866d1139014651f8975141e287c1998b63000601fc56f85390a66029400b8b670e6e0144084825f11e61db43f98c7f0e1a1dfc2d5405180062d8c1998a3f12ea01fc05282790ac6321444080d703da16ec02c8051017603541f5873881ab000c052827916c60ccc51f8975141e287c03f80d7190a158c02c8051152e010c2dd81ed110215141de829b05521534336889c8177169c3048ba504060532028c5330a72000c2dd84b1025a302402880eb18ee10dc1ff82f4802f035c04b808503da3154139804d1122078c07b83ed0bf230242528016814b2db42db407f8666035c51f8975141e287c2b18b63190a000c0f685bb096222042db8b6d010a016403c813b0b3a0a7c11e805f0be22c4a02ccb6d0666035c51f8975141e287c2b18b63190a000c258817705ee0234336890518fe2d9c02c804d112101be0378b6c80b32db45b38c5500120fb42dd800d190a01340f6817702da01645b68b6718aa0fb42948273096200241248243048e01fc1de80a50536240429c853302a2164203fc24704e616ec0f68b6d0a8a082c12c80e91185016617b808d00b201cc2b7835f14aa333461a405980fe045c02c407f96ce0034642804d0a52029448084d1098a237452a834b10921a5a02cc25918ca03a406b8d8c806300c423a8b72806300c402c8b690fd62daa02cc05900fd023617b84a680ff2dac018807f04621b345ba84a70fe6280c5ba88811626227418f831480ff02dc2488b6b0d8a1b3401882311402280c4f980d700b22dd4253888100fe11a4042808d14022dac3668031046201645ba8881094e124450183a105261d1444e408d823a2c4c44e83250e8a171c1768b731936017c6d3407f94022dac3668031046201640068b6716ea129c2488a0316da01fc12d83a105da33145b94059851e124401882311402280c06b800d16ce17941db881d10ae116c1a78058806300c45b4808c806300c4012847516e5023607180db011a280c4f9800d16ce02ec26385a501a9038e06d808d1402280c0068b6700fe1caa06ac0d5098d036e3658b6a81ab179421a83b70959023640e8b6b0d9a1b2c5008618810b04a4071406996260e4a02cc3b70bca2db426489190b4e12f45638068806300c423a8b72806328045b586cb0d9a00c41db8a01011900c66018b74801b00345b540178b3a09cc2ae8c4a801b00c45ba80ff001a2da443887eb004a0164375400d81fe00c4001879716ea25a406d86eb0006048c0a082731116005c4808b7318aa148c14d804101aa228c4da800d071a171405b8491020e047c2bf808481b7000c091814104e6222c00b890116e63154291829b0082035445189b5001a0e3415185c516ea25a405b8491094e017c44b810d0042036c042410d81aa0a7c4e1872708661a2a042c0df021a159a006c65f16e617145ba896901aa22ac04282e1020e07bc3f587e100be003414f83e5138610cc24a408591562dcc2e28b7512d202dc24880d5028e11041d08727092a02145ba89a713461bac3f987f515b2179a042c567055e0a7c4f089db055a05b4629805f0c9e12f417a808519f9051e45580b7198a2c241eb89cd0929041e2e28b7512d202dc24880d50dd6009408f848119620a7c0838196823f25a46ce8a1d19d2269c1b9405f83de1fac6394017800609cc06a8b750282047c4b480170fd6059405180a100be1e5c001405f931621a450f887b143a2db4342804d00be2dcc5728c72802f0ed400b8011111602dc24880d516ea193c3758b73097a171c01285a105ce22845848c73134e22ac0a383d7131a09844c9416793162874658416592d20004001827301aa05043f987f50396129c3dd890502ca09cc05b849101aa1194397840113860a7c15d82d90aee2fe20b2c1650e5e2cac2348b6d0bc505964b4800304e6124406a816512d2) (ReplayFast.packedGroup 6 0xaa02ac0550552089c1ce8287007a2cd4789886313f63a8c0118c5e80ab2c5c1e5829b129e025c322405196d61b646818d8316ca38440398dd1069232ea015cb670d8e3dcc79980731ba2340c2bc82eb1c22360c10c80d916be0d5c3578c2f16ca3adc01581e7044e0e74143803d166a3c4c431802d13f616d475086711b2d00f67b98f830139008e56c80ca802b02dc0398b6b0db22d941d1811116e617642ef8bf318aa008c00a803d034e064c00088d9113a028c4a98078807b2fcc0f68b730b762dac36c8b65074600f41398c5500a2024c3a4874d043a317c04b405196d621c436c8bf303da2dcc2dd8b65074600f462a80b70bb2177c02d80d70d961b343dd87210656237436c8b6504e6315405b83a300aa01040d0848112a609cc5b6852907da012c6208051053d01565b2827318aa02dc1d181ed162e03fc14d894f091210fc5b6804d07da19d454b812b16ce2e7402a405b88520a8c46f8121162d00565b586d916ca09cc5b98c55016e0e8c2dd81ed0bb2177c5f98c73002a01cc5b586d90bbe17645b98b650222315405b83a30b7607b4170805b00f22864647894f1296159c20a806f0aca03d4215818d015d01be05b82e100b616ec20a842b0e4a022200ac3e10176253c5b68529009a0fb405c80ff0536169c00a88ab1962111c089806f079102ee5b28273016e0e8c58b804101a612043d440a396ca315414d804104e6055424081ed0bb2177c01c801b02da058412282251b4a028c2d3856502ce03f407580ce807300e414f40b996ca09cc00881a101a6115408d40af8146335a03ccb6d0a520fb446e805080b712242128414804702dc2dd81ed02ea02bc011828900b601e4121829f05c222641ae814f09120aba04bc3ed16d900f65b586d916ca00f429e817508ee0a24031813b00f21f5a01ec737007a1eec21482ff11ba1dac43e403d96d61cdc3f38b6b10e200f201cc3e10536055401c81ad0f5101ce039806701e22daa047cb691bce1492045c74f012d01a624f8d54804b01a402c88130116204c02c8043004a3192045c08b16d9010e02c808b11ba02dc021802501c1010e02c85bd093e252c4b683bf01ce04945b982e1082a052c0a78a6d189a010c58b408b91ba2dcc2dd810901c22eec4a5406996e6007e00f808b00b201a446e80c080d32d3c5dd8b6d102609e405f808e803f01642ce81ed015e237404580590b7616740f6874f15b202dc00f88130962038407784e104ee01a402c808b11ba2b6406080670b3a1d3c1d181ed0b76007c40980ef04ee374468b880b05d6208c3578e11185e03642708f730222038424f8ef5096202dc7858d971d6e3ccc27f851b0a1602ec2b2840d05da1bdc62e86b716be0d5c05c8ad90e9e23740f680fb16861c24404883d0656107462040b9853e0f8405c809b01c2127c2dd80b7081a0bb468580ef04ee0e8c0f68c550536055441e8b5d0082033450384810cbe259c49b869081732d9c6c180b9039a270408085b51f06089c01680e48177312c064816d08a101a605d8069021a11745dd81bf16da03cc07d87090fce1a8c32e891f096903ce4098ad90e9e237402c85bb0b3a07b414f83e101361154079811f02e6013c065823910fa10a2072c841073a3c4c59a809c818328fc502895c81170164084881280b32374045800301e22db4072805916e601940608b690e9e23e408c82b516ce047c0be8273001a3494070833f093e19d404d809500660fb44808c870207040c685411f96ce09cc0ae894881172374045811916ce0034409411d96e616e425880a481c716f407180d50796068c0b788c70e51041616381051ee60a9c16a411585ae0522082c11f023a090207ec12d01f900262588009113d03be15b833a807f133c01f40d18a860b6a066c829000501f603e8b66818f0e9c06340cb91c6054a042c08516c902fe14680d0806b00d450f82730b6e2db40268529152e224405f85b716da032c000814481970584095812d0a52013413c82730962240408a81c30272032c06681dd03b60fb414d85ad1146197c0828afd0d12136a05fc3e1094a0c3c1f68901027205c447681770cd61ef439b832a807b1c845cc8763065500d62588a1f16ce09cc01a85b716da09e40268529010a2a5c448812d025600cc480830f06a2255425280ef02060a7c0b0803d017e03340c085ad014a142426f40059ba2001208fc11f06c101ce0398002823f08d4004821e804b0024012408d811a2dd202fc05f16e90276004809c823b002411440538012014a08cc36f16e904460048198821f002443c410d80121c12084c00908e9041e004852e81ff00241fb40f980120f8a07bc0090a9503c66968b7481d332145ba40e599322dd2071c0091715036e2aa8b7481ab002448c40bb80120fd2052c00906c5027e00483cc81170ccc5ba407f8fea2dd2034c009078101964b48b7480b329545ba40318fe62dd2014c00907f1009623a8b72801f15e4439863d06ca0bac0078dd0803f02dc11d40139e262cd4009809e801300245b58812802f0b4426f400980122da45b587eb10e20ff40128969026a01a4365802880132dcc2588009006207b42fe801716da28644b4807f16ce016406d833e802f16ec00b8003001209e4045811116d6007c36686cb014a2c445b5801f0d9a1b2c36280d7002e16ec0f6807f16ce))) (q (q (ReplayFast.packedGroup 6 0x2db4563873700f2001c4538a1909ae00444b384288023286419f400f96da01e450c800109361cdc5b988130a76001c2dc84b1001e0084464804503fe25b4507400f96da204c04c8ac7053e0aac03640098002126c3628b73102614ec17485b90962001c00180670b4a02841d2810f0a2a07bc5ff80b300120f84657805710cd002605e80168003001c0008737004a00245b680c312a500260018079000e000439b802502be340c0078d8319be293470880671a2e092c6e8857905d6056c3578c2f01b23adc5b988711ee6204c7858f3300462b6446e803f0d9a18dc247865d10fa002417f80e1057e3a8c3b08ef5109a216c51e89070f660ce401d80611012200c1ce83571bca37f4143828b19ce0d1c01e400f800e000439b80250046237401f86cd10fa1dac17f40018e9e001c012800316ce09cc5b988130962000436680410f760aa40078033002203e42fb8ad911ba01dc0b18806801f254c5b6400180f2001c0018b6704e621c440984e10fce0e8c00781930002259c039886b120206fc015400f80f2019c001800710e213841d18a4d17d2038424f8d1710262dcc25885b903de03dc77a8e111ba2361417782eb04321abc61780d905fe2d9c7c18eb71ee63c2c79984290546197443e86e51a0636cc14181e700c20d5c021811f07da14a404f829b07962c5c08b8d0b015a37945a8801f0e06003c6cb8629073a00b46788013075a02746848ad90a36012c3d5404396ce01e4003887109c2000c5f4887d009e197415183a310262dcc25885b903de09cc5b68bbb020e2b6427f850b0a361c6444481d702660a6a020c6cd000200cc4a98b6c806701e4033800307462d9c40989011c2237446c282ef05d61b1468182190d5e30bc6d98d17149a0a0c06c86cd01ae09cc7c18f731e163ccc08f83ed06ee2e24294804d0536291c77a80c5136a365c0f38d0900d201841ce8357050e02744a98136805728645b68033023e1152012c18f034e1b2c214401f96ce073c03e401b96da150c00183a300d6126c16f86d70a46208417188ab1151003e7088eb7000e3c2c03c806703ce00ec113827d1d4600b446480dd015236cc5e686bf0841001e5b98f8300f23ccc40980031bce001c5268d170d8a340c5b4801b003e019c0888ef5001e153c6e8815b133e36fc75b80ed1c2210ec0388ce7005a09f41ce8d9703da03ec7b9824f040e01841ab8f0b19e20eb401280070d961b3439b85f7156e0ad2012cd850026041404e89f90f2a0f3c05a401b96d2204c00d808918aa2dca00dcb67000e1b2c366874f0bee2adc15a401980ba095c0318672800f1d3c5b48007003225b45a78b72803301045b68003004a012400d801900f2204c5b48007037e061c29588dd09fe1aa428184f708de00ac06a402596d2009400140299236249c0704015923a24a4070400780822db403c881316d200545f9800716e60e3c61b807910262fcc5b480b70b7a07b4001851b004a010c4d880190036127c1d187a9162e05cc0988b28802b2da4708804116da01e4409806703da153c6e8802916e6047446a83bf0af200540478051018e1bb200ac00300822db475184a916d2384403c80670052204c088811d1356340c0078c2f0df607b45b988d5037e04347c186c71d6e3bd42a78de71ee63c2c6e88f3303ce27ec030803b11ba00940218357073a038468b801b040a021409f8cf1002a218c0aa8071075a365c7898c5519ce06c46c182cf00a500a65b4800300822db440981ed16ce047c139852916e612c4014810d11aa03e446e802500860efc22e81a1089a006401c404180822da45b98079102607b446a8d46808301e45b48d4716e625b45a780408113000c0858090808301e45b4881301122d9c62a800304e62fcc0888a19114e16f40f68007119202dc5dd838f0e9e03842d3849f12960e8c07d8d0b162e05543d4804117ca32cc24086df1311022603c881317e62da408885bd03da000c39b8ac7011201e45b48b4f1775022600388c9018602dc5dd8967071e0b0c07085a70552127c4a583a301f608bc58b8d5701a62d543d4402796e616e4013404590e2204c04c87510089021e5b68a190d9a23243dd86b3112e0fba03ccb6b102604245b94073867e259c214406f893618aa034cf0b1a8a089a031c0470252021a030c2710f5e02aa02ac08b16d500de06b86c5152d00d650f8a1d0ce900ae01b83ca803f01cc6e880b1133e153c7088cba803b00340018c650eea347c06b8034802b07b4144806900c60e8c05b85d301c5001e799807302223bd47088dd116d61b642bc82eb002a360c10c86af185e153c02881e71d6e015401d839d1ee60364785827106ae00745b38b6516e617642ef851909fe237455b8f8319e2211c0038b6b1a2e2d9c46e8d8300e61b645b28a4d1a062dcc2dd854f1c222fcc6e88ce70e06379c015805a800f2b6424980cb14b2317c3dd8b6d037e0cfc00f8945068e012450d809d06a2118c7c88f93072e001c60d402b82ea0184384802b007d016e6cb85b480ab2dac7518a19067e1b2c36689528057142c41f8834803b01cc0888ef51c2237445b586d90af20bac00a8d8304321abc617854f00a2079c06c8b67016e2d941d18f0b1ee62dcc2dd8bf31e663adc00e80210422350c6848b5f06ae01547858b6b0db200540888ef51a86008400e8d090422) (ReplayFast.packedGroup 5 0x2c008800315ca006c0078b69016e2e240038009102631540268273000a002c06b87bb113a037c65883e10ace33bc4a7843f01021292008c01115ca006c004800f16d23154026852904e633bc009833f037e127c01a809b012a0fb425282fd020600e2000c00100b1007e00080f0803b0004046401b8002017a00cc0010231005e00084c6802b00040744013800218945ba40118002036a007c0010871002e000807e80130004032400780023042002c031000300145b38b6b000201e40034005800200145b5801d16e5001e2428144800b204c5b5400196d6000c4098b73096200040028b6704e6160c013800900160e8c007800711ce0c2418e81430dae2db448089e902ba229c0538910800f2dcc000800516ce204c2c184b1004e0024005800f00060b7c24d86cb04e614ec17480070ea216e44388011023e0ddc06883af0e9e0f2c16680190655004603c881300060b7c1d182730a760ba42dc8b6d114e286400883bd07962404154815d0aae029c507891080232db450c88a70936141402e8ab51b85003e03c881300060b7c24d83a30d9a1b1406b853b05d216e4258896d058602940de806f0a0a0aa42ec814f008e2e0c02e86d706ce00dc1ba833d070e0b1424181ea8017204c5b984b10002009c0028b6705d2001c438800b16da0c243a784e105fe07bc007800316da0134294830900ce09cc50f86e910f612940c3837b01362ba409e807b010601d40ab8414801f003c4b6801117360eea007c079000e2e6c503400b8026003c03c8a1910262dcc000858300060014003875110e21f9c2ac83bb140e25b416188d50c56275c3a6814f002213ec00f800a802701540034011800600145b38b730b7201e440984b10002009c17485830a0a011c4eb814f0c56190429d80070ea221c40178029002a002c0e986a10035003e00381ef00a900264098b730962001c08781ef00aa035c004400580f2001c438800110261d4439b80050132002e00a80290f4d001603c88130002003c39b86c716e6001c3a888711ee6000c78580671ba23ccc06b86c50012340c68b815b1dea15e4526809905d6365c195800b0d5e32dc3dc87bd0f6a001412b82550706317400880131d461bec5af8357002e0ddc1398635022a016c113832f073a3c4c1438b350079005e39b80010936204c0038871001e0c243a88b730962009c1d7853515b21ff2009c0030e6e204c438875101320cac3de825700221cdc03c8045191d004624d88130a7616e4258896d00de0b32007c01116e6204c000853b05d212c400183a30936003c5b680791432229c563881300ba370c36b82a9010d003e013800e8023)) (q (ReplayFast.packedGroup 1 0xc36680008007000400186cb002d000e001801916cd000e0018b6d003d000e00186c50001000e5b98813001a000c00a801c8007000c0028813001a) (ReplayFast.packedGroup 0 0x16d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400086008208000000080004000000000000010008000000420000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400086008208000000080004000000000000010008000000420000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400086008208000000080004000000000000010008000000420000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 58, 87, 100, 158, 175, 207, 213, 219, 229, 230, 235, 250] 0x400086008208000000080004000000000000010008000000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j11.mp hpred)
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
    exact (j5.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
