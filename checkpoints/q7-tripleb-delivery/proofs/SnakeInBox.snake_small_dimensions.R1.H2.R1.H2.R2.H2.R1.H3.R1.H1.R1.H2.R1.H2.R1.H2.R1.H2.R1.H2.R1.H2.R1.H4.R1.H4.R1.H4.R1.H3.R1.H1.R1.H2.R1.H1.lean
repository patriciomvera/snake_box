import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1da2f45682d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ba2744d895) (leaf 0x138840))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb0d5a2b2)) (leaf 0x3783f0600bd1742d05603c)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1b235c64859)) (.fork (leaf 0x16228448889) (leaf 0x131832))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xea1941a825)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15629451883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xd0d9a244)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x103145) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17e2844f897) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x11e80c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1422644b889) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d22a453889) (leaf 0x143856))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12681c)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 2 (by decide))⟩,(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e636c69893)) (.fork (leaf 0x18622c41803) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1de2c45782f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17a2744a88d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb8d6a236)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16a2744c895) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb615429813) (leaf 0x20238440861)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f63d4798b3)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xd7da8248)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee35c63897)) (.fork (leaf 0x15e27c4888f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde13c1780f)) (.fork (leaf 0x1e22c456891) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4e899) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x120810)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ca31452865)) (.fork (leaf 0x1b62744d893) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0xe3dc024e)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021fc3b85f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2c4578a7) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x1398c2))) (.fork (.fork (leaf 0x10915f) (leaf 0xb4d62234)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6589b)) (.fork (leaf 0x1a62cc49883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2944a835) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xd45a1246)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee3646b897)) (.fork (leaf 0x19a2b44888d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc54831) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x11f80e)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22e44c889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2ec5983b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15e2b4558a3) (leaf 0x146685286))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xe0dba24c)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 13 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19226444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x128649276))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xbdd742e6)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722dc5a839) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63cc69873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14167b284))) (.fork (.fork (leaf 0xee1d439863) (leaf 0xdbdb024a)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15e27c4780f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da3946686d)) (.fork (leaf 0x1c22844f891) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x121892)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de3a473867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ee39c6b8c7)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xe65c5388)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 12 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x102a03) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17a2744d81d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb2d5e2ba)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235464859)) (.fork (leaf 0x13625449883) (leaf 0x106605262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2d459835) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de39c6786f)) (.fork (leaf 0x1662ac51883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x10616d) (leaf 0xd259d338)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x19a2744688b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17e27c4d897) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc357f2fc)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1722644a889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2ec5583b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722c454889) (leaf 0x145683286))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdfdb824c)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa34c62895)) (.fork (leaf 0x13224444809) (leaf 0x12c828))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17a2744681d) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xbbd702de)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2744a815) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023c440871)) (.fork (leaf 0x1822e45b8b5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x108a0f) (leaf 0xd9dac248)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19e27c4788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2d459893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14227c4e821) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xcad8e240)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b62744d81b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x128820)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 7 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021fc2f83f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f63cc758db)) (.fork (leaf 0x1de2fc588af) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c72869)) (.fork (leaf 0x1422744681d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb6d66234)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f636c6985b)) (.fork (leaf 0x16a2744a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e29c4b837) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141852))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xd5da4346)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae34c63897)) (.fork (leaf 0x19a2b44680d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x101147) (leaf 0x15222414809)) (.fork (leaf 0x1822c4568a9) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xc758723e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d239462865)) (.fork (leaf 0x17627c4e89b) (leaf 0x114621440))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1f62ec5989b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2b45582b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xfa1d439835) (leaf 0xe2dbe24e)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 14 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ea3544a855)) (.fork (leaf 0x19623445883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x6604c)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x10a163) (leaf 0xbfd782ee)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc54839) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xdcdb224a)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1a224447889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x14227c1081f)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1822844e891) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xced96242)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1f63ac6d8cb)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14d693524))) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xe7dc8250)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 4 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 12 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 8 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae35469853)) (.fork (leaf 0x1021e42c839) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a26c4681d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb1d5c2b6)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23646b859)) (.fork (leaf 0x1a22c448889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xde19c17827)) (.fork (leaf 0x1722d459895) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15629c51883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xd1d9c244)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15a2444688b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x107145) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c4578ad) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d632c5586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc2d7e23c)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b22644b889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722a452889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdf5b724c)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x18624c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2bc5582f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23a472869)) (.fork (leaf 0x17a2744a81d) (leaf 0x125643484))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb9d6c236)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x133836))) (.fork (.fork (leaf 0xe615429843) (leaf 0xee1cc33863)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xd8daa248)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19e2bc4888f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1822844f89d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xc9d8c240)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b62744d88b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762bc558a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0xe45c124e)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 7 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c69893)) (.fork (leaf 0x1021fc3785f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1de2c4578a7) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2844e88d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f637c6d89b)) (.fork (leaf 0x13a2644a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x20230440841)) (.fork (leaf 0x1722dc598a7) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xd55a3246)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x15a2744680d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x12222408809)) (.fork (leaf 0x1e22c457891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xc658523e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2b45588b) (leaf 0x144858))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x12781e)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b235462895)) (.fork (leaf 0x11e23445883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x5602c)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11d88a)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba3546685d)) (.fork (leaf 0x16e27c4b893) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da3345688d)) (.fork (leaf 0x1822e45b899) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xea1cc31853) (leaf 0xdc5b124a)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1b235c6a899)) (.fork (leaf 0x14224447889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62d459893) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1c22844e899) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xcdd94242)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17627c4d81b) (leaf 0x1378be))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1da3ac668cb)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2b45582d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0xe75c7250)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(inc h 12 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 8 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 15 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422744a88d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x10115f) (leaf 0x11a804)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1a625449883) (leaf 0x107607262))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1622b41882d)) (.fork (leaf 0x1ea2d459895) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x123816)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15a2744888d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11620c05803)) (.fork (leaf 0x1822c4578a9) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e25c4781f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xc4581300)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722844c889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1da394568a5)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe05b924c)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 13 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ea35469855)) (.fork (leaf 0x19224444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5)) (.fork (leaf 0x1de2bc5388f) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239464869)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13b846))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xbcd722e2)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ae2644b893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc5a899) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x12589a)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xcbd9031e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b627c4d893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1be35c678c7)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xe5dc4250)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 7 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e635c69853)) (.fork (leaf 0x12622c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2c45788f) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x13a844))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb7d68236)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb615429843) (leaf 0xba16c2a853)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13d673282))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x124818)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be35c63897)) (.fork (leaf 0x15e2444788b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x109147) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b454831) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xee19c23827) (leaf 0xc7d8830e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea39462865)) (.fork (leaf 0x13e2744d81b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f62ec5983b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x148689510))) (.fork (.fork (leaf 0xea1cc32835) (leaf 0xe35bf24e)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15623c45883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x6a054)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de3ac6586b)) (.fork (leaf 0x14227c4d897) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xc0d7a2f2)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc4c839) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xdd5b324a)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c23646b859)) (.fork (leaf 0x16224446889) (leaf 0x103e00260))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xda19416825)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14227448821) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x122814)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1de39c53867)) (.fork (leaf 0x17a2844e89b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x112a23)) (.fork (leaf 0x17a2b45282d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x105177) (leaf 0x129822)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(bitC h 58 0 2 (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e43b839) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb155b2b4)) (leaf 0x1121bd)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1f23646b899)) (.fork (leaf 0x1a228448889) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62ec59893) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3ac678af)) (.fork (leaf 0x16629451883) (leaf 0x140850))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xd159b244)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13a2444688b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x105145) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc568a9) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1be2844f88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11e88c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1722644b889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622a452889) (leaf 0x144681286))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdedb624c)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 9 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba354698c5)) (.fork (leaf 0x14624c41803) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13a2544681d) (leaf 0x125643274))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb956b236)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xea1cc32863)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f63d479873)) (.fork (leaf 0x1111a5) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xd85a9248)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19e27c4888f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622b448831) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14227c4e891) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x120890)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1762744d88b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d62b45588b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0xe3dc037e)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021fc3b83f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1622bc5388f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422744a81d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb5563234)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be36c6585b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc214427811) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023c4748d1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xd4da2246)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be35c698c7)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x18620c21803)) (.fork (leaf 0x1822c457891) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x11f88e)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2023846c8a1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x102159) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2ec5583b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x146685508))) (.fork (.fork (leaf 0xf21d439835) (leaf 0xe0dba372)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(prev h 13 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3646a895)) (.fork (leaf 0x1922a444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca15424845) (leaf 0x87)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11d80a)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xee1d439853) (leaf 0xdbdb035e)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1f23646b8d5)) (.fork (leaf 0x12223c46889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1822844e899) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xcd593242)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1a233c668cb)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xe6dc6250)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(prev h 12 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 8 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635469893)) (.fork (leaf 0x104a07) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xb355f2bc)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b23544c859)) (.fork (leaf 0x16625449883) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2cc52895) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de39c5786f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xd2d9e33a)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19a2b44688b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc56831) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc3d802fe)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644a889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f62f45d89b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d22c454889) (leaf 0x145683504))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdfdb836e)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 13 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ea35469895)) (.fork (leaf 0x15224444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc60881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23a472869)) (.fork (leaf 0x1ba2744681d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xbc5712e0)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63dc79873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x142854))) (.fork (.fork (leaf 0x10a16f) (leaf 0x12581a)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13e23c4580f) (leaf 0x130830))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844f899) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xcb58f240)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17627c4d893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1458da))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x1288a0)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 3 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 7 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c69893)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12b826))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2c45782f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce19431843) (leaf 0x11b806)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2744a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xd65a5348)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee35c69897)) (.fork (leaf 0x13e2444788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x104147) (leaf 0x19222424809)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xc758730c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239452865)) (.fork (leaf 0x1b627c4e89b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1762cc4d83b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762b4558a3) (leaf 0x148689288))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xe2dbe37a)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x13623c45883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x6704e)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3ac658ab)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xc05792f0)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1348b8))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f22e45b899) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15229c52889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xee1cc31853) (leaf 0xdcdb2362)) (leaf 0x1a233c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1c23646b899)) (.fork (leaf 0x14224446889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x7a0d416825)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1de3ac738af)) (.fork (leaf 0x1c22844e891) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcf597242)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1d239c63867)) (.fork (leaf 0x1422744d895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1b235c6a8d3)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17a2c45682d) (leaf 0x14685c))) (.fork (.fork (leaf 0x104177) (leaf 0xe7dc838e)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(bitC h 58 0 1 (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b6354698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xb255d2b8)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c4c859)) (.fork (leaf 0x12e25449883) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2d4598a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de39c678af)) (.fork (leaf 0x16629c51883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xd1d9c336)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15a2744688b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x10c145) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc56891) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xda19422825) (leaf 0xc357f23c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1422644a889) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1d22a452889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdf5b736c)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba35469855)) (.fork (leaf 0x18628c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe619431823) (leaf 0xba56d236)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1d239434865)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13f677282))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd95ab248)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15e27c4788b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb214424809) (leaf 0xea1541a815)) (.fork (leaf 0x16e2d4598a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844f89d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xca58d240)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822f45d89d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xea1942a835) (leaf 0xe45c1380)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 7 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b635c69853)) (.fork (leaf 0x1021fc3783f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622bc5382f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb6565234)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1aa2644a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe214427811) (leaf 0xde19c27847)) (.fork (leaf 0x1722dc59837) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xd5da4246)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be35c69897)) (.fork (leaf 0x19a2744680d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc48831) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13e84c))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xc6d8623e)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13e2744d88b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762cc5583b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xe25bd24e)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 14 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ea3646a895)) (.fork (leaf 0x13623445883) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x5b036)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63bc758cb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xbf57723a)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba15422815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0xdc5b1360)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b235c6a859)) (.fork (leaf 0x16224447889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1422741081d)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1422744c821) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xce595242)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1de3ac678cb)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xe75c738c)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 12 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635469893)) (.fork (leaf 0x1021fc3b86f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2844e895) (leaf 0x139842))) (.fork (.fork (leaf 0x10815f) (leaf 0xb4561234)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6985b)) (.fork (leaf 0x16625c49883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023c4778d1)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x123896)) (leaf 0x1d63346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c63897)) (.fork (leaf 0x19a2744888d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1be27c4781f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xc4d82302)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1b22844c889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145e84506))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xe05b9370)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 13 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x15226444809) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xca15422843) (leaf 0x85)) (.fork (leaf 0x15e29c4782f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239454869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xbd5732e4)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c23746689d)) (.fork (leaf 0x16e27c4c897) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1021c436851) (leaf 0xdb5af24a)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762d459893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da394668ad)) (.fork (leaf 0x1822844f891) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x121812)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17627c4d88b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1de39c678c7)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0xe65c5250)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 12 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c698c3)) (.fork (leaf 0x14622c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1622bc4782f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb8569236)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa25449815) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ca2b452825) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x124898)) (leaf 0x1ba344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee37c6b897)) (.fork (leaf 0x19e2444788b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c456891) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xc8589310)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea39452865)) (.fork (leaf 0x1762744d893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f62ec5583b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0xe35bf37c)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(prev h 14 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19623c45883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x102145) (leaf 0x79072)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x14227c4b88f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xc157b2f4)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13225c4a889) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822e45a899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722a453889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xdd5b3364)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1a224446889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x15a29416825)) (.fork (leaf 0x1e62dc59893) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14e29451883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x122894)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee39c53867)) (.fork (leaf 0x17a2744d895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2b44682d) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x106a0b) (leaf 0x1298a2)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 12 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x414e8298c26a16f414c61250b5a0a6308a859d053184142c68298c1ea08b411460450afa08a301a856d045180942ae8228c02a153411460050a7a0ce2fe2852d051174d428e8288ba4a14341445d1509fa0a22e8284ed05d1709415e82b8b74a137415c5b95059a0b22d9a826d05916c941865ab9061209a2d2284cd0611689425e51785a0a12b28c412b5093945a08ea848ca2d0471423e51680f8a11b28c403e508b945a01ba844c9eb210f1d8448150858c7e2aec31e5083873e42062d6863ca0ff15bc2b88a4aa0fb1d1c48a88e8a0f71d1c48a8778a0f334b43b18d2ea0ef343c8168d10a0eb1aa435586ad0d5e4094839c7f30fee292a838ca37042241be2db869ca0db018402e506b946a182c5588608a0932df45bf9043895201b451e504597fa40ac5ff5053983616e460e504f981629fc606504b986e30e4823c12f0bb228d282acc29206630aa832cbeb17d229dc5e05069818e2f52833d06717ca2f5482d906720be41445f29069172e2e9c5dc906720a241745f2906917ce2f345e78bc1176a2e948328b94a0b72eac53a8baca0d32f545c68a6b171d419e833906920a22ea482f8b9b20b62e2c82b8b7b20aa411c825904f20a641148218ee91dce2c2a821d043163141168228b26a0a7414c598504fa09e2cfa825d04b169d411e8238b5ea0ab41545b65069a0a2417c82e905720b22ef45df8bad174e2e5c5cc8b8f170e2dd45b39069209a41245a38b4916862cdc7c08b34a0d32d5c2a38b52a0cf414482f905d17a22f4c5e0906317722e9c5cc9065970a2df45328b7ea0c72f045d58a6f175941868308b33204e2cd2830d049166d41465ce9031173d417e82e905b1711417682e905f20a241348248b5916b62d4c5a38b4916862cdc7bf8b34a0bf41645b4505da0ae2dda82dd05b20b241545b5505ba0ae2de282ccb61205e2d8a82bcb6f20522dc282ad04720a22d72823d04b208e2d32825d04f20962cf2827d053209e2cba829d05320aa3b9c7728b08a0ab410c58b5053a08a2c92828d047209a2d2a823d04b208e2cea825d04f20962cb2827d04f20a23b947718b06a0a3410c58a504fa08a2c8a826d04720922ce2823d04b208e2caa825d04b209a3b8c7708b04a09b410c589504ba08a2c82824d047165241248258edf1dba2c02825d043161d41268228b1ca08f411c8248ee11dbe2c0a824d0431621411e58f904594622c6a821ca2d161941060048aaf001540fe0048aad001540f60048aab001540ee0048aa9001540e60048aa1001540de0048a95001540d60028a5b000d40ce0028a59000d40c60028a57000d40be0028a55000d40b60008a53000540ae0008a51000540a60008a4f0005409e0008a4d000540965198a2f148d408e5188a2d148940865178a331485407e5168a31148140760058a2b0011406e513800aa033288c00550179442002a80aca010015404e4ff800aa023265c005500f932a002a806c9930015402e4c8800aa013263c005500791a6002a802c777000d400e3ba8006a0031dcc0034fff8ee2001a7fec76f000d3fee3b680069ff31dac0034ff78ed2001a7fac767000d3fce3b280069fe31cdc0014fef8e6a000a7f6c73300053fae39880029fd31cbc0014fe78e5a000a7f2c72900153f8e393800a9fc31c940054fdf8e46002a7eec5cd000d3f6e2e580069fb317240034fd78b8e001a7eac5c5000d3f4e2e180069fa317040034fcf8b7e001a7e6c5bd000d3f2e2dd80069f9316240014fc78b0e000a7e2c58500053f0e2c180029f8316040014fbf8afe000a7dec4d1000d3eee26780069f7313340034fb78996001a7dac4c9000d3ece26380069f6313140034faf8986001a7d6c4c1000d3eae25f80069f5312440014fa7891e000a7d2c48d00053e8e24580029f4312240014f9f890e000a7cec485000d3e6e24180069f3312040034f9788fe001a7cac47d000d3e4e23d80069f2311e40034f8f88ee001a7c6c475000d3e2e23980069f1310fc0014f87887a000a7c2c43b00053e0e21c80029f0310dc0014f7f886a000a7bec007086600127bdc007086200127bcc007085e00127bbc007085a00127bac007085600127b9c007085200127b8c003084e00027b7c003084a00027b6c003084600027b5c003084200027b4c003083e00027b3c003083a00027b2c41900113d8e20b80089ec310540044f5f882600227aec41100113d6e20780089eb310140044f57880600227aac40100113d4e1d780089ea30eb40044f4f862a00227a6c26700093d2e13280049e93098c0024f4784c200127a2c25f00093d0e11480009e83089c0004f3f844a000279ec22300013cee10f80089e73046c0024f378232001279ac11700093cce08a80049e63044c0024f2f81ca0002796c0e300013cae07080009e5302440024f27811e0012792c08d00093c8e04580049e4302240024f1f810e001278ec08500093c6e02d80049e3301640024f1780ae001278ac05500093c4e02980049e2301440024f0f80620002786c02f00013c2e01680009e1300ac0004f0780520002782c02700013c0e0028025000d3c060028023000d3bfe0028021000d3bf6002801f000d3bee002801d000d3be6002801b000d3bde000801700053bd6000801500053bce000801300053bc6000801100053bbe000800f00053bb6000800d0005) (ReplayFast.packedGroup 6 0x174c88788cf060a0c0c8bc8965235145e651a8a3912ca1c4c26c9201204a28d42e991ff1472181c322864922f246d489b91b30ace45cc8fa913aa2e721b440c91cea21f460c51d8f071e1200d401b8a3523fe00e451c902f1e16409c18383032286443c26c88af1172207429c85650ac225948b95083873a420a900cfab1f6615628fad03f140e28944cd86e2a2f328d48ff85d30c0e191455f88af1172466c51e82a322e546b68fc89eb0eb2452c7df8902a3f73a4c81d8e94a3f327ac3ac910910da47cc48651738e2628d42e991a90c0e4094324913b22e647f64c2875923fa292a8b9d13b22e6292c43f886d0ea2473a8b9ca111451460e7838f09006e28d48ff80391e16460c51a8a39205e45cc51a8a3912ca28d42e991a90c0e19143248a3908de233c38984d923f240943aa91fb131a46b445788b9233644ec525881d23f945ce4b28a3508de45cc321917903a2260c10182090c6d45ce8b98983119e28e423791f4a30700dc51a8f091e0e460c90086ff03a5480601b8a39007240bc9008205040608248d284b1130628d44b288cf08de47dc8fa52019e123c1c8c181d0a3ff1bbc37f81d2a2e7233c7d5917301aa07428fec87f10d947ee23788cf0e2613648fa91f99f563ecc2af51f78c8645e431b51f5a04a43cc3aa877f0fb1460e01b8a35147200d401c902f1e163c1c37785d3119e4564887871309b222bc45988b90a7228f42b28561054625948d48607204a19243aa913b10da21fc52590411422460a8f9cfb1226147c610181d0a3df1d7c48151ed8ace23528cbc76113d6465a8a3c6ef228d47ae81287451089479e46290faa227460451a8a390946126c889874523ce409481086430ba218228f3d1811472128c8f351e993762b944e051e78936444c3a290210b1a40928f2c2e7153a0b8a8f1c5d7129947866d38dbca3bf175c4c1877f1299477670c90391c35476e4c18952a38f3ad48e351d9a1c2219a8e8d1811472409487987450f6228f43be91d0a3af2a7c1e451d58d4a28da8e9c31f0785474614f82e2a39f1bbc26c8a1b0bc245c437151cd94760e7414151cb9026207417151b189fe143c8d891aea39346cc8dc8908a2fb45f475f51c7a2fa3af28e2c9131222292a882c5d10b6644128e1c2ff149147063c487aea37f0c648c751bd8e261c840e851bba36215628dcca391ffe400c3d651b7946a184c3118606a36b1bbc26c8532a36728e47f98ff50f5945ce8b991a50e4207428d3c5010a22469c8d8cab70ab546ae51a86ef235546be27f850f0ab146b651c90f30efe1ec28d5c5e1235328d43038fd30c0946868d08a34a26f3edc89b51a78a0214442ac5137a26e40928bcd1791469456e51b915b0cfa441a8d2c8d108de458a8b7d16f146d468e26a8492a3433f6c7eb8602a33f1664812519d94760e74142519b917622a4172510fa21e456445d82e4a33344e48ac91472285465e8a58862a32b0f7c1e35137947244dc80087aca32719b42c5519187be0f1a8c7ca3f07e644aa8b6c9f522d946361d48110a31727ac87d91091f6e409289bcfb7226d4626322863ca30f19143248a4aa30b39741b38e5ea3072634514518194721ebc57987aca2ff220c525517d9d7240f475d517b8e3245ba8adca37229627bc8ad51799f963f3430151778b62452a8bac61d0c32458a8b9c46f22c145c63418681204145be4f6916d8b6e1a6a8a5c81b229545ae283851b0ab145a65078a28a2cf1924321913b221240928b2ca371026441c4f791090d423f3c81251638aa62b1c2aa51618e2613642a9515f9f7a40928aec67f0cfa40828adc69b10c619fc33e875b2041456637784d90a61455e2f0894ea2ab13842985153803202028a8cfc31f7e1a9289cc8a92271453e2eb8952a29b3efc302514b903240828a4ca370d4a2b8c34e51478dfe074a8a2c7dd0fbe292a889d1131471450e2988ac70a5d42563b19094a28322ec45482e6a27f3eec812513d946a181456b8602a233446451b513b93ca27a4525512ba25628fa89cc8b3117628f414f82e4a26f3ff4812513590d62bfc43251339f7644c68029024a25f28ec3e88af30f9d443e377910ea25b1d2c4e688e4a1c7438c51e512b87ba0f22894cff12041449e51b867b13da1a6a892c81f2041448e51d9121152e0a0a890c2871475447e33d8a3ea23b40f4203511b860a28ea88cc67b220d445e51a86ef0bc2443288ac3c5147d444e3bd91118e7e1eba887c8a909ce14c2886ca3508a62594302510b872e0e6431a510990c63fdc4345107946e27bc34d5105a05619cc2c9858aa207079c0eb51018b6618d287fd02b0b2617742c550fd8ebe218a87dc86b15e221a287cc9eb1002218a87bc87313ce219287ac5d121b943ce3f087db204943c64f58a3ea1df28e422887e10f6543b619490eb87e60f02874c8bd1186292a873c3f513f628da870c87121c1439615482ab203d438e867884121c321d481250df946e0fcc03c81a4a1bb16cc2c550db8c7e2b4c31c50d993c6274c1e450d78e92245447350d58ffe200c81050d3946e06b454381a8a1a31f5451d50cf947a20f47fe8840a19b0a8414e901ea1970a9c152901ea1933b6c7755077a0ee346a863d0771a31431683b8d16a18741dc68a50c1a0ee344a82ad055186942fe82a8c32a17b415461850bba0aa30ba85cd0551859)) (q (ReplayFast.packedGroup 6 0x1c3c89352af80c60172956ca3908a622a48c052ab889a1832954c5ad0c754a9e3a287b6a54b22c44558a4aa547497c4ce83caa5431fac525529f94761f3c3eb8463253240943f38a4aa53b400c81252998fca4a6294dc94f15ee252294cc7e920494a5e4af894ca52b135c2238440a527150429a52918b7212f434c81a4a51f4974946c4d509ae4082945c77f251325744a652878fc628e2942d10120414a0e31c927925033e74812527f91d22bac475527d9f623eec2aa527b907628f293cc6351f9a18e293bc7190b6218d293ac4af204949ce51b8105245d49c651f89b715fa26fa937c1ad146d49b64a48ad912a149ae1e38a3ea4d31c4c2a95267947e27ac4db52658c0e28d2931c77f147149867e58fd30c6d497e4e883e1147d49762ab923724b7158c8125259815e0c141735257939a270292ac76110d9494e5338188a4a328d4078816302ad493e0d880f10315493609e820503a1492e1f181b5030d49263c987972041491e1b183652045491604f80a3203d490e19a8333203d49061bf8385149148fe51d88cf051148f63f887fb204948ee51e874b114620244e69232a47328f44208aeb108548de2ab8fad0aa548d60e981dd15261b8a919c83d147948c61ed831f079947ce43691f310c548be0d881aaa45b06940d48f33245706cc81152298af215ec5255227922e244c4888915204a15cc2ba8a4aa44b397448c8e5ea44722244459024a00f28f4812849721c2210a7f2cfe5200e292a910c6531495487e4ae8787129148760c28a630311486e105812103a9486624d8530a42f198432f8a4aa24b208489252158f0a4082901c921123a292a8fbc4db113d474631e8ab70c753fc62b3913aa283221c4409024a39f1c4c8e751138f0e25228fec6bb14953c1e48d891f14953c1687987b29e17452c4db4f09806e28d451c80351e3200e48178f091e163c14783902723fa444c51f8965228e466489e9141147e28d47f885d72351450689185991472450451a8a3f228e46648e88965204a47dc9018a3922821cec3c387aea407408424d8a3d23ca231490151d18ac2128c2998a3d09b647927f8ca3922823fc48e891e5094628f28d0c7870f5d482e1418a3aa2273c1c78291fd1e1628e401b8f09007228d478c91ff222628ec89091230506262c3b1920b0b5a24244b291a0a41728e401b8a3512ca3c2c8fe8f191e0a00d401c8f07147245047848037146a47fc8a1902f2415484e6388c84a42332e40db8cbaa22700d401c8f0723fa3c2c51c91411e1200dc51a91ff228640bc8138965222628f48f28ff10bae46a2907c5d1220148368f28a3ca40f2ae42ae520ba26e27ac8e5920b15863eac903886ca41727ac8c5886711961d8c890520993d620643af8feb90da2b0c43351fd806e28d451c8035007240bc7848f0b1e0e409c8fe8965228e3fac2eb91a8a2a3454451b4feb919e480a903d1b32049480e51c8a35147e259489c9199226e451c89e9203240e44dc51c8feb21f63eac812873b0f0e1eba903c595204148164228a3ca40712dc7d290faa3ef16cc4bd91c8a2e73e8c7e19020a36f0c7c89551498ec2261c8974ff194721df426d87b10a6615848794feb94723fac7f887aea3f321b4562886aa3fb47f48fc8a37147200dc01c8f091e0e1c6425d9148a2ef28dc38c84b50cfe45ba8bcca350c8617442c68608a29328dc4f785ab146a1a7488c8fd503a61bfc4b2913ca3fb00dc51a8a3912ca47e451b84bb0e3227bc467902723fa21a48179109204a3ef48a485611e0e3c2401c8037146a45e451d830522c6156426c9177236d47f651b89ef1032452c8ae85b10d3545e64678a370e3212ec8bc515b8ebe45728bbc6ff03a545e651b917922ee456a89ac5650cb21caa8d3c90715de242a8a6cfc5229945e651b89ef221221a443190250eb63ef48ae86a0a35b176c8c1c5950b1547e601b8a35147225948fc510f8b66240a8fccf071e1200dc51a91ff007247e42eb91a8a3f347e488788cf230628ec182830305fe25ec01b8f091e0e3c1401a80391e3240bc7859027235a1c840e851ad947228d48d691ff227a410c51d9179146a47fc89e8abf0a0222bc45c919b234e28f490082a31f3e40942eb86070c8a192489d9169149621fc43687510b2a40828bcd1370bae181c322864922f247fc51c91b3226a47b48fe89e913ca292c81f8a05139228928fec86d22963efc0e8820323fa18d28bcd0251f56128c2509135147a09540e8859f050a07ec0e9838f03d229241f19178a3eb28d430e86270c0d45e60da8184a3fb14fc2a38532a3db1fb48f651ad946a47fc89e91ad204a3eac8c58595229547e64679183147600dc51a8a39060a0c0c8fc8965006e28d47848f07007247fc2eb91a8a3f300dc7848f071e0a00d401c8a39146a3c2c78c902f204e259451a91ff228622cc51e919b054622e445791f90962175c30386450c9244ec434888314961c7c8b1861d22d147e651a91ff228622cc51e919b054622e4457902523f2175c30386450c9244ec8fe51f9a04a28d48ff913d228622cc51e919b054622e445791f90bae181c322864922ce12dc8bc91f50a9245ca8fad13b147645a4525887f10da09543a8828520420e8c7df8634a2e7150429c51798a7e151c29c510fa30628ec7838f09006a00dc51a91ff007228e48178f0b204e) (q (ReplayFast.packedGroup 6 0x431e86390bd25fe33f285ed2c71a15431686290bd25fe33ea85ed2c71a11430e86190bd25fe33e285ed2c71a0d42ee85d90bd215a304c85a50bba09630fa95ad2b5217642cc8558c10a56b412c61e509fa13e4ad4824909b209a426496452998b2e19cc9b6529f8d5228ec35686af0d564a7c3ab902508c61f4c94c92a0a52b4b7c924902108d24a52910c87310de4884870511b8f121e3c3bf911b05c549561fa9254a45b48b451b53eba05201e402e53e9a05604d408380e6a7cf079407a8188a7cb04b496d530d85ee4c329f1c2f7147a273498653e1a052125c24953dfa052127c24952a98c864aa281fd03f140a28929eed02900be01729edc8cf111a0ba29ecd02b063a03b407352ab946a191c95553d7a052025403c805ca49f28d44af859f0c15494e0d880f124a6493a9ead0272529460e8159182a44f40a402e5257a4ae28fa917ca37020648ba914c911122648a491353d3808e01240258a3b130618d28b4d02b026604240735041a08245a290cc4df243145268a48a3aa7a340a48d15071840a41c29e7d2dd042d4f360f381daa0f740d483d50dda056437287ad02b21e943b68768a3ea7972fac2b48be8a7930e6c820830308354f1e2998abf0a714f160e98a8b03ad4f0e51a815314f605529e0c3c9147d45368a68a34a77f40c404953bd879228fa9ddc3c1147d4ee63518a36a76f1a7c51b53b58d4228da9d9c69d146d4ec681b872aa75f183451a53ad858628f29d5d02d0e7140ee81d8998a75340f450153a7a06a1de29d2c7cf14754e8e81f840ca74340c4269539f908628f29cec83f14794e6e2dc8a31021d4e6625e8a3100f5423625e908ca72f40b41155395908228f29c9d03911a94e463db8a38a71f1ed451c538d8fae28ea9c5c7d114754e263e98a3aa70f40ac0735385858228f29c1c2c514794e061638a3ca6ff0b2451e537da066173a9bdd02900b94de68138032a6ef40cc08e537582b228d29b9c15314694dc60aa8a34a6df055c51a536da056162a9b5c1a7146d4da60d48a36a6cf40dc1105365835628da9b1c28114754d863048a34a6bf182c51a535d8f5a28e29adc60514694d663d78a38a6af40fc51253558f6628e29a9c28914754d4613f8a3aa69f26ec51f534d937e28fa9a5d04114514d264db8a3ea68f270451f5345937a28fa9a1c9b9147d4d061e18a3ea67f40a424952cda082106a99eca350bae2594304505b946a19244b48608a0af25bc92f88e4a63700fc51c8459146942b6856931b17e62fa42b48beaa6374c6c82b8bd520b6415c5ea931b267a4b345e38baf213e4ad4824909b209a4b2484c8b4114be2d0a82dcbc1178a416c966533d975602745d6533b840a077299ccdd52282375a99bc15114694cd61358273203d4cce51f89ed0cf649c2998c0ad0156407a997c6eb094e14d2996c2fb11460b9a87cc76121f146d622991b4a117410c845532b98d6192c63653298646407a993d04108354c96813878108da1102840c64321014c8e86d92790c8e4092990c97b263f253c57a8946a5934b245aa5057a0ae2f7295ed2bd1d5d4c7695e8eaca637415c5ef5049a0922e0295ad2b517214c664b9894ea62f28f43a588b510794c563d88a38a62702c49575311830e2a040c5530f87420e3c524530d947a0bec51c930b8e962112984ce8912fa3a2a957d02905424aba983ccb90d6232ea982cdd510ee375a981d0cd05ee0baa980c65702ee409481a9022a5ff33d496e8cf2a5fb331c6648cb9197632bc5488ca6a5f7360c3f18d84a5f31a6c51b52f785c629b417652f5873e262451d52f3a1ca0f32953d0f3254e4092978c0af03b94bbe085870f146d4bb6439886f14954bae400880521d743ac51f52e985e20bfc17652e7825a07940ec52e5946e12ec88352e3873a04941bd52e18f1a112c3d752df8bba178c81052dd84121c7451b52db83d6074a96cc305060e4b5e25d8552a5ab0f0451f52d38b6e18d2968c12d03a54b3e4bd9100a0c3429490e50a7946a42940fa8150a0d328e47c98f9b0f59418e166887714794146237847120bf0a1451d505d8be217cc8105067a04e1102851c5ed0bce4082852c0f70b3e28d2822ca390efe25743db517ba2f628da829c80b100e408282ac95d24d9413e6c1829b1b094b2e965904f20aa414c8578c19208a4294851906720ba417c8288bf917d22fec5d5906320d22eb45f584fb16fd41a65c28b9920d22eb45f5853d171d41a65d38b95174a2eec5e6906917c1428e8518bb5214e41945e450a5a14e41948528bcd17c6419c5fd504fa096310a965cc5718aa4b2c622904f188d4b2e8578c15216e42fc82cd04b188142be857905920ae2f8c96590a5179d41665fb905717ba2f545fa8beb14f22fa282bd2cb17962f2483192cda1422ec2965d0a121462eda850d0a125964b3482b905925924182966d04917054b2e95a8b92a5932d4c2388b50a58f340481b8d02a58b34ec81a8d3ca587352451c92c31a9209c46a552c394761e0c6a552c19c16233c70652bf94723a044b88e7ea57b3aac92f8ea8a13b3b2c81f8ecca5773b4c8208ed4a14b428c5dd90a5256a417c5cb50a3a1464aec824909ca5774ad45ca52b9834a28da95bca370b6e1c3c35152b5971a12f45c752b397d22fac2be857720494ac66be8d911b26360c6c28d77153635b2893ca370b6e) (ReplayFast.packedGroup 6 0x113c2b18536aa1b43848128745273d542e4ae94eaaa1315842588558aa0f28fca82c3df2681540e1c192e2aa0328f43a589e1246553fe51c845312de4d62a7ec4b7267d53ee1c6837aa9f322cc22984a70df214c2a7bc5d70bde4b6c51a54f583c607ec0eb54f3946e16dc25d89f525f1537637794dca9e316e448154ef9f363e5c29954ed8ac2128429a54eba94252c2a54d4a9146d53a651e89e1262d539e05080a5203d4bd697a839d274953969b58a8326d1538e81094d320cd53862d793b8a9bf255c4a854dd8ba61b8a9b9ca3526e629f49ba5475a1e61adca3a54db81be037452454d9939a497c93554d7895e15842af54d58892419aa69c5e90bca4082a68c129203d533e91b85571f365282a66c20303b9532e9d293891fea4a0aa64c5df0bb64082a63c4af0d6a4ecaa62c44b20cd530ea5d901ea9834b7425e8552a97f03aca5ec109270d52ee075811f270d52e67d78fb90ab152de2ed9182a8db28f43a5946ca96b128c2b08534a96713cc45284a30ac21bbc29a54b191da23ac3a3859b20493ffe4758fff11c952be3a093aaa95b1ba4a55c5e10dc54a9e9538a38a95312bc35694a7a3aa2b549da5481814e5202a52c1e7014e0772a51d3e9203d528648a89172049527e25593e0a93b0f7c92f9342a93717844af8952a6530c84994549993da28daa4bcf1f2045525610082131491524e01d80a502464de2a48ca3f07be49aa8cad195147d523e1179396a91b041c9c3548b86620cbc80f548982c6059c811548780d24eb2a42c32729070f6c1e65481840607ac09081dca8ff28fc4e69342a8fb13ac99f547b85fa22d451e547984ea09dc80f547780d228f2a3ad1450d6643caa39c75b275551c60758182a8df3fb4481546d947a228c919546b8fe228e2a34ce612131519e71c8e52a8cb38e472650499c56380482454639bb637baa30d3f71b95517e6d88dcaa8bb36c46e253ed9b12367a9facd5d1ae54b166ae8d78a58f4b1c96250c1997e334a85eccbf19b1430e64a8caaa0f3325465850a9a1523212825d04b18c54fe66258c62a803412c62e540398963172a02d3ff1cc6501472553ffa582501472752c1a5824ffca018e2ca5834b0471d53ffa7fe4124a008e02a7ff4ff49ff8df0a7fb4fec9fe8ddca7f74fdc9fd8dc6a7ef4fdc9fc8db2a7ef4bfc9fb8da0a5ff4b0c97f8d8aa5874b0c83c8d74a5874b0c86190bd21823492961d2c31abd430e9f990c327ea33aa9f9d3f127e633529f8d3ef27e233029f7d2a127de32b2950d2a127da325a8b3c6450c8e459a950d0a92542321a854d0b1215231ca858d04b2162317a836d0291de6432c836504ba172412c62651ed915e40e48f651358dee40dc89a545b919e0c2a980c65102e64c028c9c5e5205616cc2cb9192a347206c24c90290cea12dc8d151ada0561a048d6545993fa168aa2bc21d01fd51561898310a8a70c4c12e54518626020aa27c3a9048951361ff83fca8970ffc121544988160feaa23c40b04b5511620482d2a57b102411f509d8812071a95fc40901f542862048070a15f42bc85052b5a15e2f6495a92bf17e142e685790b9213a2f6a8fdd1fb2579502ea0592bca81f47eca075443a816503aa20ce5b1cdd50fe72c8e6ea87b396c736543b9cb239b2a1cce331c8d50de7198e44a86b37dc82654339ba637a2a18cdd11bd150be6e98de6a85b37446f3542b9b4e36faa14cda91b79509e6bf8d94a84b36046ca54239b02365aa10d0ab1ad141de66f9076a83f338483b541d996e332aa0dccb7199950666468ca0a82f323c65152cba59631faa0ad2cb18f942865ec90b8a15f42bc8508bb2a15f2ebc5e350c99d864322856cec1219142de7618ec6a17f3b047635413a826319a82cd41318c94b2ea0992cb18d142ee85d8c4ea827504c82c90bf216e42b48578c16a82742ec6295411a1763142864cec5219145f675b917ca57b3a9c95e540f9d4a4af298ecea326395036750931ca3f739f48fd540b9cf647ea964ce792591502673b92c8a13339d484c54079ce64262a02ce372583500c714504d9c12413284dce072135477670291dd2582384a8eed1dd1c41500ea0094031bfe4b047075403a3ba3872a00cded27ff37649fecdc327f736bc9fccd9d27ef361c97fcd7120f34b0c6ad50ab9a5642aa859cd29216542d669390b4a58b348c85e52c3a1824b0c9628d2120f234c2962d2c51a7d4b0e9618d4ca0ef33c483b50c799de431a862cced21894b1e67490c2a1834fd486092c719ce4bfc67b52c7a58e34129faccd127e732f49f8cca927df324c9f6cc83254331bc854cc5b2163412c62450b997de4ad2825d2bf209642e48588c0f17da42a2825d04b18754afe5eb909d975e2f0a84fcb43213d4aee5a0909ea193432495d909d1da14aee95d8ed8a193432495f909d1d9d4afe95d8ed6a3f747ec74892bf1d0d47ee8fd8e9aa5934b2474792bf1d094b268fd8e98a133426474692bf1d0542668fd8e96a09b41349608e16a09b4774712509ba1364b0470a509ba3ba388a824d04925823842824d1dd1c3d42ae855904920f234e2824d2c51a8d42ae9618d54a16742cc85590791a6d42ae9628d44a1674b0c6a950b5a16a42cc83c8d34a1674b146a150b5a586354285ed0bd216a41e469950b5a58a350285ed2c31a9d41de83b90bd25fe33fa85ed2c71a19)))) (q (q (ReplayFast.packedGroup 6 0x4e52b63c80d101e4082b62c9ed2d8727349a756c1946a4ebcb5fcacd24c95af651d846f130e4e92b5dccb9038232eab5cc97b129d5ade50d93c4ad6b28fc33d89ef26915ace2598866ad63079c9e256af824e4b6ab56ca3713da16dc9dc56ab97d615a45f456a9975613745d656a78e2618fab52d4a111d55a8e810874311dd5a8609c969f84060762b4ec74920495a6e37c935aac9b3974b268e5ead33081404c81d6ad2f427c95d90b12656484ab4ac8c1113d5a4e034806b24655a4622d844520cd5a3e6b78d932d1b35dcb45cd571ac15a266c78d5727e959be8be940d238e59bab43c3dd24395a169d98add25f15a0e3bd87812041402e805900f12155a0633b967f814e079c9e2567d85da550c13494e6acf71dfc4a6567992ba2542b3bc763247d4b2e4e6874311c959b646788c123c959d61f38a3f053e474aa0ad2bb282a59d462c96732cda4b2ab3ad059259559ceae98c44a577302c8528c0ca13f28e484f845725755656aca8a38ace337f4b008dfaacdf3b24864566da176504aa86d50d147959ae27684b5267d59a604c812b2c81599e51c844b25c23fec98a5665825a598e1ca837aacc313c4b2fc46729895976879923d2245596e9958c46acb328d401d83832caf03d499b5655814e558ab29c12b2c7959467fa900110d5593e0208f0926f15936497892d2049486e04c921aac9727b44e1564989e2119c83356478e761d4c9d555fdabfa242ab22c4ed09e24082b21d0011fea2192aa5ca132a95556e51a86470bae556a87fd0210b6a43faa95d52b146d5906024963cac7f4e5cb0382531476260c9d2563d80764de2b1dc7e10ff6448ab1ccf8f1f3215527c0cf811efe154ab1bc5591f1a154aa9acff92a6958d651c902529621d1c8019390ac6728fc4f7934eac63158c227950f2c5f2af4299562d8aca159c525562b94721fbc4ab9390ac531584257855cac4f28f43a784a72465589655f9204ac4740047fd939cac434094231925cac3f28ec4c1846f2146532ab0ec561095e1562b0dc39706f5586625a93d0abe728e4acd895d2a2257ca8a7c965229d585e09c961584160742b09ca3512de167489e5611946a114c4b292df2351583e4b0903eac1b08bcb03560b9476260c23793a4ac134c547fd9358aaf7408485185a52af5581e1279396ac0b40047fa8866ac0708c4472895d1471580645d8a38abff12ec8b155fd9ff2240aafdc3cf079957e62b6856b149557de32185ab0c7d558651c90f32ac24092afac6430b564212ac1ca3921e6560aaf9ca3921e640943a39390ab0356049c855f193d65722af7c4bb0d4d57b61489022abd70fcc1e655e9a4be4f7402f95e78322061aaf2c37d149155be101956eab4327a4ad055e38c864092af0c9ef2bbf12ec43151859cd239ac8c28e491ca157767d98fab0aa94ad67288e64a0cb32e435c8cbaa15f42bc83292b4abb743cca9d55d99ac235daaebcc6b0cba31b2aeace5d125e397aae9cc6b02d631b2aaed55d24c957467cc9264ab27564c51b55cf94761f84a9c55cda442572e9c98a4aab9343847f590fb0eb212c481255c7896e4082ae2c5ad12163f6c31e55c3947611bc46594cb2b8321d42588868ab7f38f472855bd8d7a4092addc759204956e651e874f145a08f2adbc9a312915566aac9360ab6b42fc8565585a5a616dcac255b398d6195c63655b1917e292aad7cc91193156b685d8c6118ea31dc6359403028e4f2c95d90aeab5728dc2d593b91fb218f2ad4cfaf2049569e07a8182ab4b0f741e655a399721af465d52239baa488c6eb4fcfa76a3f3c97c55a192fe4102acfc965129156769028fb72465566e3a5895d2a39566639f93aaab2f09bc134901ea71328ec9c48aed21a1477e4b291deab2b34743a68d1eab2712cc4348fbd276956464368fb110c5563e3a588eeab1b07bc0f18a48ab1716349b6558993de12ec9728fcf2769561e2db897b25a656167c7863caaf31aa4abc5583a04a4a9c3a29581956a4e3aabfc59b122e238aa70ca370d565382822ca390e964112abed36d204155ee810858f26d955e63578a4aaaef37346f155759f3a3e4431f55739eee3dcc7c89282aae3082cab7c13903a155b60269492aad709449cb5565aaca43844345569840a0742ab3ca3b21e640943aa938caacb2b142599526aac70bdc17255618e8e4d52aafd35b1f2a4d7aaaec95912c6292a877c96f21dd54e6a9c8a3aaab74cf4aaccacb24c9555e4bd92d2aaab3904aa9ce551cd1554618292f6aa9f418c811554da88650248be940d217e471c856554b93024d2aaa4cf911f36155290dc1eb2435551e3ad8741275555163569024aa870ba454c82e4aa8317442ea9020aa7b32646575539aa722bb4a9e553f94721f84a9c553d947611944c190d0aa774c545739354aa7328ec2328983271154de24e933eaa6b4014435553388de452289fc4bb10d2442489f8558aa6328e487990250e8e4112a97c4a5108d54b62259020aa571ab425993b4aa4b232ca925529a05a4082a93d0e1204a1d544365525897611bc2a955239472113c98a94ef1f362af429b552189324cfaa8fc0a705ee0ba2a8ec8e51fae23b2a8dc1d11512075aa8ccfd511c5545e22893151f3a4992a8acfdd1fa24ee2a89c55d1586155aa88ca3912ba1d2c7cbd3591f2e4e428f5ca3d21c6438425291eaaa1f) (q (ReplayFast.packedGroup 6 0x551e3c39546a9ef17aca7b5623903251cab12c66f093a51f2a5fc11f297d4b869708a38a0db3bb483657e784d65f9ab6cc78d2db143fe7b890feaea3112cba854bd865a52f2b64d6c91479594e0519652ab432324ad04ffb9ff628f480096252c4554eea9d8a38b013497c4d1926aa1235d0c8485807ae8628b411b5805ae8628b411a53f9a8224fe2b42d685146d600e3cd8799204160064f59346afff2594b0457fd8e9625749ac57fb815e550abfcc8cf05da09b44658a3aa68b27bc9a257f781524deabfaca3f24864d02bf7c4a72fdd5fce227938eafe3273451f57ef8e96278442357ed89ce1c3c33d94dcafd71d2c51c57e9947e20044f596c2afcf0cacb03509b9bea426abf2c97b24f15f8e40184b721f55f860f481df14915f7e81090a30b62199cbe557dd9f1614dabedd48b2c0d5f6651c896508a64d62bebc9cd268d5f5640089ef10d15f4e059901eafa3114c51c57cf900228fabe6c0a701895f2e2cb936cadb3119cb6c57c988ce535451c56dd88ce5b72be3c9150eb2241abe2d5fd20495f0e3ff875f2f1d587e51d961f2c155f0624d93d0ac3f1d6cb0f57bf8c8e18eabdec9df26ad5eee3ac958720495ee696e951aaf6f5614ae29024ab171694ac557b5a6824decbd857b383ce061abd8c325064e407abd7d483290a0c9480f57ad8886419abd5c30505dd5ea6058937aa51f408496e82050406119c8519279251d5e9e0f28186af4b165c8528184a1ff3db47b4866721fd5e4622a9358a86f1d2ca7f5435a86a50dabc5d78b2f222922bd1d0b12152484cae98c58af2b5e549828a3caf433c7478f8186a1275d0c84951dd9bbe5bb6b768df323b95e7e4928e5ea9cb539451b4f279e4a3ca40c34f219e423c9c0c3579d9e023be451b820524595e6e29a8ab10a6d578e32395e2af3305bc9b357978cf219dc81057959baa0b3c6eb506f93ea41babc9c9db26ad5e466c192871b095e3e3a193aaaf1b3e3c812578b9b0a360c14a978994764bec51c57879b062a6c6c25287a50e0a6451d5463a8c64122bc2cd850f4228e290ac78b24295e0e51b84b30d7a5e069da8ad1276d5dfe2f3897b129d548633484b92a415df62748bad215e2f54b558099178242e2843c979210d5d6627084990cd25d62bbdc1270256407abbcc27114761e0c51c5777946a114c37f935aaeeb3d34811577383063c8c0c45771946e3294983976f995e330ab4dca3508a65a6abb6c0b128f15556b759554a5634ac4b4750418e3e4102915c1b124555dae14f83df07995da62cc88e4aecf029cb5857658c8616ac31e576392ea26049765761947e0fcc9e0575f946e58dc7e7913ea2db45b451b575d946e12e433f9106aeb7204440a9020aeb3205425c933eabcb0e04af252fd99924bf46528caeaeaf5284485575593d6495a922d01f248a4de2ba9c46d0baa111c8335065a0ca568c81257518baa4c928afcfcf276a457c433574fadd63902ba6c6ed12d64d5aba5c0c3017e060aa78d4f1270d5d262519024ae8f13e427b9020a97b04d4a5e57458cf627bc4e157438e9a28e2ba0c71125f15cfe02791ccae7b24345698906ae772734b9957398dde03ac51a57378dd6129c29857358ce2274c4e1573391ce2b3447657318cf627b44e1572f81de060ab96c75f10cd5cae3af93aaae53273c4e1514991824522b93ca3726ca29a49b5572581d607d40c157238f0a52bab90c97b2e3f1e248a7571d92ca254ab8dc98721115c663ac8866ae2f27ac4e15715adca28dab89c2f70546550ab88d3911f2e40048125477a8f6079c06288b328ed5c3e4f69348ae1b0df4a7d570b98d631b40b981772045496e2b0925aae13060c79b8186ae0f03a40809386ae0b28d42ce895f26b5474e51f83db23a55c0e96e82050ab15c0626e8534adff4394b7ec3dd2bd55bee8669562adf313bc2ef846929895bde1ef93acadeb22bc45c8a4aade728f4b12939caa9b4c24aa6540ba612502a9ffd6711c4e427caca92bb27fd4b06b388e272576427caca92c11c9950d6b389434a093389cb389048a8d34c24a345407a612501ab78d2bb1c4e59c484f95952582394a8eed67123b9504695d9410a58f565496350b5ab2a42d29f8d2bb213e4fc466c50b3ab2a42caa10d5952841416695d9058a1774aec85d504ba13e4aec8255413a576504a9fbd09f2b2a4aec9fb8dc4a5874aecaca909f25854fbe95d909f27dd4fee84f959525764fea97fd09f2576565497f8d9ea803427c95d9400a7e74aec84f93f2addf427c95d93f119a542a695d909f215142c695d909f216142e695d909f217142be95d909f215d4a8695d909f254232c2a0cd4152831505ea0a9416a8c34aecaca909f28c1510e9849442a3f74c248fd540fa612503a964d309259150269849408a873389ca1c54379c4e50da84dd67121354136b388df920995bb67138e2eadd7389c71856e989be138c81056e791724d5ab72c10b270d4f3610293ccadc71bacb664f17a66e3c5c9b756e1826604dc80f56df821a4d92b6ec4d70bda419ab6dca3d20425b1c39f9232adb3135c2f694d4adaf04f409f901eadab484466356d392aa256c52556bf9eee118492e52ab946a4aac22686472d7d5b461bc8e70ad9f4094a508757121151be33b86790e1e16dca37902129a63e2496956cd8e2617ac37156cb8eba5662b64d39d15ce) (ReplayFast.packedGroup 6 0x9b49a8596b915258041765969815e55bacb3d6a917aa5aac8585965a45649ba85cd6a92171637e64d8caf31bd658e23788cb0fb16586c088d7ab2bf28f445984a724f5657617b809b05d1656e7d48fa710cd656636e8cceb2af1e1c3c69020b2ab410c0c1595392ba23b2ca8caa324d5653e336866f204165360798184a1735aac85c594b947a228c90256618f165982ca4c449271d651e09c94ccb28b410c034939cb287438442588512c6d65064a78af9129964fe4bd894cb27b45748b8990b146d64ee3d187a50a6164e62f8936cb26f2424578890aac73118496790db204212dcb1c5935a14a03d44725933840a28dc259887520e264c67da9238b25f04d409d90e4b25b0bfc17982e6b257166493f54f3946e1c64a795929947e0ca4bb0592783ca4b42c92d0c51986335ac91cf2f257164860f281dab0bf16dc48750c7840a0762792d3ad1e4a4dfa9ecc10b27b14316a0990c4a0ef504ca0e8cb520ee331ca108cdb284e431c8f09811285a35eca1a8d9128763694c2f954ca58f504c963591fa826431aa0fd413283d6476a099076a587504c96152ffa8264bfac8dc9ed308564664e2962cb22f136c454889eb22b166c92d591392e228e2c88c89d016a0b92c87ca05141e58b2a20ce4921563954a20954d244a39a2c86c77f1471642e10181d0b21302b40239378b20f439c84359058b4a4db47e98640b20728fc4c188cb21d64eec873876130ca12dc92485b31205640605784dd2a4963fe1eb93a2b1fb61c47ff8fdd204963ee0f294ccb1f328e4c6c83832c12114c51a58f79166114c29850f98976232c87c5555947e274c400934ea85335846be92b128463694a148db9285a3734a1a8de32876426caaa954ca56335f495858f581ea07940318182b1e728fc50e8813269163c626c86eb0dc563be7b88f6d08de6142ad7ccc725fa4c1cad758ed9f6e20d44199710b1d70f9c0c158e9a4be273c0c158e788ce623abdfc4652f7d63962d6864d0c79638e635866318d96386237871324f1637e9088cc2aa4b1c64a9258dd88da4e92c6dc837106a2392c6cc9711471635e38c85b70d4d63569128e64b1a7360c6c2904f2bd963464e69716b19f3ddc7bd950caa4f4b7410296bf2a12549ac66d5c12a4d632e7e8927eb1931b943788a4ab18f11943238638b16762cc51e50e98c8a192487458c5888e4082c61d03520496306870983b096643eac5fc1b1031162f60c481852fb662ee8218530b17312dc2a958b7a5ba0762c5ac4a3307562ceba490e2b1634574c57c467306560f651e8871307956eebab94a10b5a56ec48658ada9421d6448658ab9ed23db42e885950b6255f2bcec0772f3962a60da81af1491629e77b8ef121c962968b98530b14717bc2eb941b03ca28d2b93ca3703620414b9356b9872a5ae2c50c6730cea4082c4fcd83247a3612c4ed2dd0e1e440aa9cd5732a71626e2da936cb13325ec1b4894eb12f06cc03297b2b12b28fc40e9348b12760c455894b4a8273394bed8ce2a87350e4a09989118c1504ea098c78b12331ac6368a8f18b1623e27194d4b11b0a7cab1588b8b3a1d2c4725889922e28f4a5084a321c5621e0f280af025a4ceac42cf992049620e92f89cd2701620619696e49e2328d498d81f526e93c4e7898f1126e961fe51b89ef09765d7ac3ec75b08d24082c3dc4bb2c6d61e61259396b0ef1e24c3ac97b12ba254ac39ca3f21965412c38c8e715d223aa8dbd1b7147d61be27584ef204161b651d804f060a4d42c35c16902ca2922c34d1711385619e24d933eb0cb218c57d8864b0c7233c46082eca77f226cbbc82e4af43408c91580671e433c8479397a1277d618609c81dcb0bf36e47348dcd1caa378c84d974eaba7311c9fc8a3518ea31dcae98c592805617605381eb03a5616e96e846f0c716166b648a38b0af0c14acb91e4b0ab07940e9585386fe53eac28d0a30c69613e38884d90ab152ae50d871109b252aac26ca1b20ba1c44c25c4d90dc5612640c90fca2ff21ec8bf5847946a190c2cc935eb08b231446782e6b08716dc4bd8902b0831c2c2b2855cb07f01a40c1583d8e925bcac1dd0e1204a1d6443653d59ed64f52ba9d2492ea560e6235846926a160de0f380a703a560d651c874129fd60ce38c92d2b063128c2b08536ad3b2734a5096a52e761664b4e582f86560cb4be9582d919657fac15c1893053299c0c5582780ce408ac12c0af2c2d4f5696f93d4b04732e40de8cbab043497c0c1581f8f321e6c8ae541b83a629c40ec541da83a506c65c8cbb1966329c5488ca4b03b273c472581b9146202444f4fb38a663ecc298581983ce0772c0bd25f139a5d82c0ac987241d45a60779168a16b2f54b5490aeadd73e6c7c8855aaa7f54fc51d54c791e628dc8e294a111f2531abdad7b5147d413682696eaa18b431485a5059a0b231e2a1cd41318f55baeb759438a1575bac72150b3a16656548558d6ab02742cc6b35811a1663592be9c0b12fa55f6e0fc86ff14695a8e4e696a29deb3bd4bed514f92f6453ac07c1e703ad5b8e26c96e2ab5b5aa495d95acb01b079c053813929995836134829d2c195fbe45997eea90f28f41f39486a083260482056618baa5982b5fcf752d7d590604b9640ad971decb6556c3ad8628fab62d6c5147d5626ac48a36b0170c6cb0655998f0e5662b01c22f2c05))) (q (ReplayFast.packedGroup 6 0x11bc46592372c3d5016cd18a38a9e340b43af94f12fa559c6b388801280967fe1ca8a3b015e0e5c23784dd12f65f4c81688cb22c6542425b98512c3e25049248fc726855016b3899ed25ce4b741b4836f01ea27340f280a709ba50141b8837312f667fc4f5894112864d3ccfa906f04065714cc9925b2f9228e44599099266e3e8c2519021204a1184880506f93d628dc87c84bb147641bc97186953066240c233915ab41b28e44599337af3614dc22b9336b3eb0e541cb95c2a80b59c4a0299ed06de0da41b9897b33ea649c4f583b9314e6834be959f5b3da67d4c935a0d81da4e1c1a585b9154e242a9fed02b0b664ff4be959f5ace250141b7836906e20dcc4bd89eb33e9682e1b7837112f65b64810902b0b665f4cab58902a13320043af9598ae2b0facafd59f581ea67d45539937121a16e43b19387272e5f4aa02d9ed324e0e5451d836f06e6501451c839514761dfc1b7837106e611bcb8a963f919658faa02d8a72e2954060f081fb03b13d5632a903ab3e367c48105671b3da649c51f967105520aac156836f333228e445999ed06d2029cbe980ed1eaa129ca804f55a5ce07947aa5671947e0dbc1ee9340a7fb240c3b19396a57711a4a6a509fa1aa40ac2d989032ad6407ab8ad7d3320203b4b8a559594761d84aca50498ec24122acac9f5308556d68be91c72b69412646599a9897627d4c3258d59c923944c6a4f559eaa3d8c51f83dd33ea5dcc0c18189277a0d34cd4540da81a471a7aaca3f079e0d2c7aa93bcaf4728fc1e783eb277950a61e783d5149141be8378a36b353064c873908b07f251240395a03894e53e4cfd9336b3db67b44009a02b34f669ccd49428a88366a4a2056a999025aa4bd15413b34e5aa464094132092565484f92bb27fa37ba83bd9a7335241dab4bcc812d525a5aaa6d9a92a994ffe64096a9334e504c9ff52c1b34e5aa4640941325814c26cd38c812d52504c98492bb1c4e59c4aca909f280a4262b78d9a719025aa4a0996f0a7db669c9f653f1ad5232049f8542bb34e50aa8f0d9a723c1412eb54904aa7ef669cb548c8128264fda9f7d6a919024fba9fdd9a719025aa4a0993faa8035aa4a0053f3ad5232049f956efad523204b7750a9ad52320485450b1ad5242c2857d6a9215d484e6409212a5433204b5492a0a8333204a0c5415990250546468ca2a8c3669c64096a9282651828bed9a922f9471ecd491c6b413669c6d15a079902322ad02cc8119116806cd38da4b40728e4d0199ed0d061a04cab9a00b40767b450d89cd13d6270ad00ca1b12f625742f58952a3b717ac4ae8a1b0efe476acffc9eb24ad67f682e8952b3f722cc22b8530b3f322cca8059f794761c4ccf9960ab39f1e54ce759f581ea0f741a559f3928a250437155679476232c2319566b3e316d448159edb3da28fc156836f07ba4d02b3ad0f32711675651d88cb08d24e928c7d2f705fe29240f981fb014e0772cf6d9ed231e6754b3a518fa31e28eacf6d9ed146d67be87091f8b3db28fc1b7836912f603d41ee834b154e676451d99ed06de0d349de59ed93ea67ae3b0890cb3d316c49e959d986de0da41b8837312f6598c2db9936a31f28fc1b7836912f6463c8db80f507ba27dc1a5876133b1679e26c925b0a756796389846730a159d61b9836f06e20da4b319674b3c70b9453982ecb3c30c1405782e2acb316b47ee9936b3b716b448b9936aceb0dbc1b48a3f06e625ec8db80f52cea0f744fb834b26822464c9b973d0b7216cc2d68759270e5ba487290272042126cced97db0dde596499b8a3911661d2c22b9007334214dacedc49b147222cc3a59007089e496c29d59d5b3aa28ecced97c2aa8b1aacaa259df81da4e1acedcfed06e20dbc1b483732cc625ecced59dd93ea610acedca3f236e03d41ee89f70696676648c890cb3af3e3486859d58f261d6cbc7560b9196582ace9d8e125fd674699882e2b39f229450f84e72d294dae50f84e70dc54bfe26c88cb2a125882961cc81334e5aa496193ed2f0e4bfab37d9a9281e59baa60d211194949ce51b8105146e06c493994c126d567369b08fff2bc5672e7e188e4b39340dc52459c7998a324486159c592be17844a459c3939a01a451e59c18b2e6072cdfc46f130618e285ed0bd218966f6c898948b37703bcc7559b9a9160f32cdbc95f328166d64ae8948b367497c1a2874b11d966c63888665295966be2289024b35b3ce40c5594b8e96652acd5c0f531d55e1e6b697871add66a675889f71d65669e6cc99a71b3220146cd59a7947a0a8c6cd54179902322ca0b52fd996a4bf2b9fd73f1475669651f8a1b2699668e29a8ab30a71668651c90691f362bd49c7599f838206f4811599d81da5232ccdca3d0e8a657ab6aca37194e32ccb6a5999947e0f6c14f9340b32f28fc14f91d2b32b360ca358d84b3273dec7bb875929425cf2ca8ca3f32a24eeaca4ca3911666522cc8d74f1ca9478e4b291e2b31f17ac990598d922a23b2a68c13129a1656e3ac995ab317430496359899f8e4082cc3c9152e6566160f29336b3073fd4801973caedf32449088c992edd660610280af2a3565fe1ee81889fef3fdc802973cb2fb1d64b9e997ba00a3faacbcd957129965de099813721c965d6182809b05cd552e463954ab2e70c1404d82eab2e30ab4171596f81de4fa2cb6ca3b073a) (q (ReplayFast.packedGroup 6 0x690c1b883731476427cc2187192ad65eec259916d03466404c29509f947628dc0579852b207541c97392dd06de4d0492f80af016602c41ac8a3f09ba0dc44bd990321ce28e445996d9213e68ca95bd5ab256e57f4ad492f89eb7484cb2d96a8ad1335bc6b18d772d11614e51f836f26820f6492f950525aa0fac1b9837130a6439c4bd83592ce2676c7ad9a4309ba1c4c9658fdf1282285450589312f8668fc92d918f2ce268fc4bd871333b61b9cd1b89111226471445688bf346a68cad1bd67111da1d2c51c518fa31e4ff4d1b849b09464084d1190249fbf1c4cced84dd2d9a1bcc3739a031fbe244448991c5115a22fcd19891534693f7ec9b890d0b7255ac7ef5a35a4b668d442c8558b46b496c9768a4b1fd622fcd1a92609fbf6874be95a03919a4d2a930d50920494b2e45287fd3465673e3fe99ceb45b47144865a1b9eee3dec8d35621ac3a58829cdc39d14760dbc96a8359147e25ec873876111962434c328915122e12c48128463225e28e27e4cf751ef2469ad20c49b2c31690ed219a4106d23f249cd80af06e21374d0d9a2d014e02cc97381e525965f2496e881d2ce20dbc1b9897b13d6676cbe192613326496cd018a0f140a24c4d2295bb094668dcced89eb2b9256ec8708ac3117e4e847ef91c5326e49fc7e390a50bfa425ca2c8700b48b1184d159638a8b3516438152cbace20dbc1b98943259620744f597c324ae428c1dc90e522ee03acd22506f8e9648cad22da45270d3f26d20939b015e13744bd92e725ba68e4d0d88011f924e6c97392dd348602bc05980b1014e68b4d0d84dd06de0da41b8897b13d6676cbe1999327fa683483752cb8cea129c4e68935259668fcd23868724b668da930c66b146e19d433984a713d6676cbe1999324b65c0cd1b97db03b1683692d92dd03ca0dbc1b4837106e625ecb81849b096e68342ae80eb08c2407c8709260ae074b74810928f08ce68aa930d56b1fd53f269cd92e725ba690cd2080af2ce2686c4e684dd12f624d47e485ed347e5b1c9309a1b2ce22734d168935347e4e6c9739a43016602c405780a709ba0dbc1b4837106e64b740f2897b13d6676cbe1925b2146126c25b855d0c46240cd06956b2e05498651d846f2756428c7d3855d0ac6158492d92612d495c0e075901eb4874e6cd169a1b06de0da41b8837312f625144a09a4313d6680ad21c4dd34364e6c0579a412ce227344999a3f348628ec4008933128a4e6cd1696713436273497392dd21064b7405789cd09ba0dbc1b8897b13d6664c9fe925b1e66126c8bb84b70aba5c0c23088c52ff24384b0097eb108d691e7ba8f790b365a92d01d2e725ba079440e80b324ae0ee4872906f01d64e1cd2280a709ba07943449a03147169160c78188b48725144bd846f25ce4b7493c92cf24b649247d3855cb47f1d24cc65a41a7366904d0d53ab8e861d749d55a41873a28ecd20897b0ec25f0ccea9a3eb4831e5c3c99a3fa2ba28dc0f296a0b47b676c8c6d83d3165688e22e9a22a1073dd47bc90831fa65a929cdda1b0d061a0479998758bd62b94c3a8a389e67655c51c5a2d872a0e5cd1680af09ba25ecd1c92dd25cd4b2e49a92cb214568be3288657204968e651d9a211f8e63bad16c395345a686ac40c0eb310151c63a196f2b45b28ec8ed8a38b4171d0cb115a1b89ba0dbc1b98a3f3436497c4f093bd26820aac154829f21ce682cd169471015e25ec1b9836f09ba28fcd0d925f277a4d041549a0b21ce676c156997d24b61c4cd1c84a3345e4092d1cc37309ba686c92f836f147e4d0415693bd21ce0aa4d05897b33b665f492d9a38a8e34b9cc1b81e52fa651c4075938703125dcc0ce8f3321164e6c8c68074b4771c4c97f5a3989ba029c3639a37b34628e2d16c2a906de0e7451d90870b7252ecbe95a0b872a0fcc1ab8a3b146e5494c80da1d2661686e51f836f34360ab47d4990106de28fc15693bb32061ffc8739a0b1471685e2339020b3133ea4389925b346a409425895090aba214c2339989120568d6b5f846110ae1572c80c39521d628ecc808a36b44b32e4ccf8cbab4370dbcd0d9a252a0a2afc26e897b346a0dbcd0d9a17344a541455f84dd12f617acc1e99db316602bc36896bf342268b2d1ad2e7015e4b74d19d83d33b662ccd18d25b345f5afcd16c46134572b0c2ae57b793f22b84cc997b6b45325743a599cb32ae5f0cd11845d20415b2ec0188c5113d689626e836f06e20dccd0c5a1786de686ca828abf1f4628fc26e967106d20dc41b9897b2c360e7451d9a17344a4b9c1019049146d685e1ce8a3b06de0aac1549a17204e28e44ae874b2d96672c8105a17a1ca03aca5d85b9342d689e15482ab21ca03aca515a25947e4eecc44d88921ce421c7e392492f86408422f9a23a0ba5eb481051a7a94224348d387570b5e4092c81ca3b20921d8451b99032c15688651d88cb08de154c7d39833a49260cad0dda1b116628e2d0fc5b9343b03ac9c35a19815e0e54d0c8a3b01d65b94a928a36b4370dbca8292330e9628e2d0cc0b3147e5f4c87293bb06aa4e5ad0bc36f06d20dc41b9961b073a528c51d8a37342b27d48435a13b42214dc7c58f950c7168467c68f990c71683e51f90ed2dca4392c44c76121ce62244865505947e0a7ca82515ba0624092cf6d0e1108d59c6b3899ed06e607940e958339476) (ReplayFast.packedGroup 6 0x4b8cd219a28a5c7690c9719926af6f580445282e4b44f179c2d897caa5c74b8cd138f55147e5edc97196710bd6689c3879525055a62241569a4306e20dccaa3836f06e640accf4910aaa8f43948138a3912ba1dfcaa392e69eab1d84cee59e9a49251ca973d2e733d24082885d02b343a40842dc846d2215622625c9866b44f28fc97196710bd60ab414f897b344e676cc4486f30dce28e4459895d0e961dfc84f8a151eaa48e4251852121e61ee2c44c7132ce24b8c3b08a372f6e17acc4499f6b44f28dc4bd8373348628fc97196710bd6689c14f82ad06de605cc1e9887237a674ad13c36f12f6689c465876114724bd484f5671ace2676497152f184164bc2cecd049146d59c61b793bb25c628fc876876121ce25ec4868917122a621cd1d52e3af6e28ec9718a3b0bd659c43899888a5c70dc41b7836925c617ac4bd8a3733b216dc4fa870f2b0a4be425994a09f5316ccc9b88d7327162264bd837306de0dc41b4966325c628fcced82ad053e690cc44925f13c22bac9de81e514723ea4821818703260772c44ca3f055a0a7c1b9836f06e20da4b31897b147222ccc439a32ace359c41b9836f06e20da451d96630bd65edcd21897b33b662243fe8afb05c60b9446783052c0246f49a096bf2a12497c15e902529421d24d1f875924f624c448686e310b646c2c44ca3f06de4b54873897b06e60dc41b48a3b2cc64b8cced85eb2f6e690c9a0950524be62242db98430e1e5eec9659a1eb1130dbc51d95052682497cd218a370e264b2ad0fc4b325f14b2e1b9836f06e20da4b31897b310e4b2abdbda43324e1b6cbdb4f5ba8023d6acc9d0e1094648e2d14c4d9324d3e9e3fe9564af6f690cc9386d112f628fcbdb837306de3e9cd219927345228eccc98a37310e68e2cc9c2ad0cf22b84cc98f6b204e11b4c289a1f21c9664e33b8679249253c4bcb5a29b452690cc938713147e5edc873897b06e60dbc1b883692cc63e9cb3899db055a690cc9385eb2a0a664c5758a39116625747d48fa309466224be19a231f865e32d14c37306de0dc41b49663147e5edc15695053486649cb38897b2782497cd148a38b39f580445282e69eab21bc87092ed238a1fdc7aa5a23a042688c224902533061ee2c44cfa312ba1e343c3995722e65e367e3910120fa5e3431e4fa992ba22cc91c90e12ae6113c9ae599392f60ab451c9a2991661d2cd1e92331f4668a2c6ec1fb03b95eded218a3f324e0dbc1b8897b27765edcc6e836f277628fc1b4837106e625ecb319992b1bb28ecc6e8fa90bd643b451b867724924354236988f14715ede7d39a43324e0dbca82837112f65edcc44836f2682497c1b8897b21da28dc33b8679339e60f492482e52c0251cc33c867724922b842f5979708da688cc2957b786e60dbc1b883691476598c9a0925f27763e9cd2199270bd654144bd97b7147625ec1b9836f06e20da4b31934124be690ca8291bd310e4b2abdbca372f6e128c43a9858b1bb28ec7d487610ffa439c84382e31f8e233c92498dd21a9664e3fe90e733b61ffc1719993060a6622a39c74328e5614e93c98b2a9e31d0ca3952cbb4664b2cb0082e4b3f3129ccfc4fa786e60e7451d9a4331f6412451b58898ec2673c51f82e305ca4d049dd88cf2c02497c87398891f4e619297ac37106e6250449892f508e24b9e9bc8a3908ae5f26459874b26b1686625b9864b20762a40c55a4389ba690cc819a1903ca02cc9cd894112865f24bf4939b1282286c1b7837307724394973902b01d66874a7997c3031e40848d18188b433640c51f82ad053e0aa4d2184dd06de0dc41b9897b03ca5f4cd0c902b01d668742dc9937122a245ca7994f130a6496c05784dd06de0dcc4bd849b157e5c0cb619a32b0a70dc41b9836f09ba28fcd0c897b32060aa4be99a1d0b7264dc48b891524b6690c15694fd01d653cc81580af053e5c0c973897b0e2668cc4598a38b06760cc51d4fc9873a5a84b25d64b14755b0e38992e6a9e3497c4f093bd032e0622b81c0af09ba4b74b81874329e2650cb79564ba09228daa3ec49b096e51f29e8c4b710064f42c81da432ce2640c4e6964b2d863f24c29897b25ce4b74d0d8931347e45ecb389903139a686c4989a3f1282614c97392dd3486592cb618fc9015e02cc05880a709ba0dbc1b8897b10025f0cae199f521064ff4d06517b946e45ecad5958524e9686ed21939b32053f264a185ed0bce5b1c4e156c393d6640ab25d85303ca640cd2196a1146e27b4b25894112865b0cb2589431282614c057897b06d20dbc1b883732c360e7451d990303ca5a8451b89ed1f92686c92d84dd13624b9c9d592dd02b65884a5d8ab92fa658a42ae9397234e12d4bd656c3ad86203c406897b06d20dbc1b883732c360e7451d81e52d4228dcd0d8fc9015e137497392dd02b65884a5d8ab92fa658a49cb91a72f5b1d8cbd699f0ac97614c057897b2ce20da41b7837106e6586c1ce8a3b32060794b508a3713da3f24d0d89cd34861374b258809101e203497392dd02b65884a5d88cf15725f4c1769629272e58043b199f10f2e57cac29d9033486286c9cd5901b1aa4b24a3495b5a3f64c74ada509f92ba1dfc4a9539b90026342c81c36f25aa640c1b792d506b228fc4bd99db21ce4e6c3b0890d122a02bcd1d539b86de4b5451f90e712f60d649cd99db0bd6))))) (q (q (q (ReplayFast.packedGroup 6 0x27348c6829f05620accbe8970526b6499485285950c8a19240c181852ea662944e6895f207e27bc89d8a37207206d4bf058a5a69e4d1c50d8941306e53c4c5253af946a175c4bd8395147628d4321846f0c763f2c9d751d9946a114c4b291a8a21728d42eb895f308d586e97a880106de0da41b8837312f6586c1ce8a3b13d642242d6910aa7a34f44d218a3523b2175cae892f510020dcc4bd97db0dde2ac437e81d903a6506c96e97f9348628d42eb92f510020e5451d9a2111965684cdf846f205667fc2ab8649138e58b2bfcc9eb32fa4c8cc189509016e2314bfc53d192f64f4497a9a432b7728d42eb95bb0946158497353d1b486476497a8371072a4f42c66c8cb31994f464008a3b27a228d42eb895f308e4aac4e6903f21c24634cf1930d1472526ca9859e3afa2678cc3196c1227a1654d109655278e52d42b3854122cd526e25198f6a3b34bd4400836f06d20dc41b9897b2c360e7451d89eb21121d844868fd122155746d218a352ba2175c97a880106e20dcc4bd91d92fb61bbc0ec941b25ba526c1b997db146a1bbca0d81d925ba2ac48a385d710020dbc4bd8395147668e4d1088cb337e40acac580b330fe54242fb85f92a4e5bfc4ce99cd1469526e4f5997d264654247999892a3b3690c97a880106de25ec8ec8a3b293628d42eb880112be611c95589cd231a5dac1f990e7146e232cab2549ba11227ac2d6910a9e67233c46292f6a647420481284612645476697a837306de0dc41b49663348628d42eb897b23b228d450d96cd0d021a0c4bd8f3329354766c1b94b52b7727ac95595baaba3690c51a8fc925ea0da41b7837106e6586c4f5839d1476421c4bd8761121a3f4440095d109464762ae8da43146a4bd4400836906de0dc41b9961b13d60e7451d95d1073a28ec3b099f711966862ae8d08712f61d844868fd12ba243847f5510b9476232cae091d89f935f6c3778fc8a3b328ec3b088cb3076118c8978a38a7a328643ca9694a5eb4bd44598a38a5eb0dcc51f9a43146a4bd437c86ef306e5f6ca0d8ab13062076496e836f2a0a451c059836906e225ec7e485d727a20ab4872902b3442598c8ec85d725ba442c8219a1f24be68cad0fda1f2779442e8408a3f2f36684c92d90e121c61d648858feaa3b3420451b89f50976561cbdd91d8a7a3690c51a837306e20da41b792f50dde5f6c51f941b1f92175cc1b8ab13062076496e897b2776439c9e88a3f348628d497a836f0dde4d0492f93bb21ce0dcc1b897db2836076496e9505228e25ec8769a3327fa28e4b6c90d4a7a328dca9297651476598c2db97bb12056886c199a2109364f42d0fc193030d5d4e7b39752b41f438487d59d78eb23faaab8c0af2ae1574651a844d2ba214ec4998f9b33ad4a8e0fe81df03b1674e92d93c6a5eb0dbca828a3f348628d44bd92f533a60ab43ff880326824b7c92f83dd12be68fcaa392ab204a4a8c4598a38a547128c57d99e91471674e97a836f2a0a690c4bd99d309464a8c4598a38b3d31d2c93d56b390ea5aca97ad2f506de67a4a828a3f348628d41b88395147654942eb895f308e4aacd0782ad2682497c1ee9a1f105267642d892cab43f678cb0090e124f61d2c51c5a0fb4860dbc1ca8a3b2a0a683c4598a38a597672c8c159d990065d4c86a58898cf26222d07ca350bae257cc2392ab21c248e42519530a5eb0dbca828a3725ea4bacd0788b31471683e4bd9a430ffe28d440192df147e0dbc156934107ba257caa3925f347e683c25192ab2049683e51f836f055a4d0492f8afb24f61d2c51c52f5a5ea690c51b8a350bae0dbca828373072a64a451d925f12be611c955983d21c24094b7987432fa244f48528595341e232c8139021095a43ea94ac59525294bd6d21836f2a0a25ec97a88b314714bd697a84a333a54bd6d21836f2a0a25ec95159d3946a175c4af9847255640943ac99d2a54728d42eb895f25564a8ace9ca3f204a5284c1e910b121967de4a2978f25bd4a8e91c954721c15746ae88a34aa8f28d448b8599326e3f3483555d1889a574429d59e9b3d2690c51a95470ffa0dcc37797db03b24b744bd8fc90bae5d94a0d914706de229451f88c5097646ecb5f913f2a0a0b7c8d8925b21ce4a8c86753afafa24ebaaa3da4333d228d42eb895f308e62d4aa352e7afa214eaaa3c7fd13ea2314c605875815e55a2c5aca350c8e113493259e9b48628d451b99e906e662d4bed91ff03b2506c96e9874b16b690c51a8a37147e0dbc3fe85d712be611c95588a5316a0fcc9de925f07be4632c5ada43146a0dbcc5a85d72556257cc23897b12a643843fe88a5147e5414aa388972472497c25192e7277961d61b787fd114a25ec46282df2d7e43b4c3a52e7a1ce60eac5ac37306de0dc41b487951476598c1ce87990f362514cf487fd114a690c51a897b316a5f6c8ff81d928364b74462963930e962d64bd837306de0dc41b487951476598c4a29a432556676c3fe88a5147e62d4aa3910ba1ce497c9de59e9943e690c51a897b29361e2451c58b5a1c22294a828893316a48e2aa3d505347961d6a8282df2682497cd1e5671a04a52847e9927e9eb731647ad58d19f2614d2971c67b03ca074ad21da4325c60dcc0f281d2a5c74b8c50d880131a259c4c3a92e2ace34b8c50d939b0d021a0ccab8a38b45346f4237982ca5c7) (ReplayFast.packedGroup 6 0x12ecafe85592407159492d85670b5a480cc9b55b5a812501cada5a7793d628ecd37876108de232c843938b0b5a16cccc1925b34ed492651d924934dd5b2e45284db2d956a0651b94f334ff69e48ae5a7db28a060ad3dc9e72da569e64fa875f308569de3c9924934eb4a34d39c4b7237569c63ac8749274d69be51d87612c1569b651b89f509761c642db9684a6e34dbc52e9370b4d7574cd025a699b1e6822d33d77b2675694ed298cc2adcf28144b086fb2dcd699692d928d0a6d63be38c98eeb4c711842ae5a61a14a23aaccec11f3339589625a9624b4bf07ac053918f278a17bcac25a5d8e8a1f6c9c752b7946e17ac38785b7256d696e8108f8530a152a6a549a59a9c24092d2bd03331a56956b1699a2b4a74c1c6535a5192ba6502d1ada35258d693e4ae993eaa5354a4be95a4daef6074ad25cbc1188e28d45ea96ab2d51692648a875712195a9608f999cb48f42ac72a545983c2077284bd7b1333168d696590c0a5cf199c97358d1b1a214c2d1bc2032fb6076290dd0b52172486c5e0518f814e4b6a7efcd77343556a6bb89211198567c650d897b0bd64c7abd6d25f278163be2d898eea7574574d2090a2a4eb0cc4197917aacd309bcb3455aba1464c7ad06ccdb323d481e51f82df016202cca4592d4ac43588492d9206a4e7522cbb0597f81ea65fab93d72724e5420e0f280b329995dd678d9774b3eb31d4d0255c381d65b92980d30118d945eebe981d2b4373634d0456c3a0fe5282b81d403242566260c8818aa79b02649e64fc9889e3f22c2cc6793481614e4a68adb12a15e364ae967915b62532c3fc77f30fd688e0c28a7b030d5f0e9098c9aa597484c86151c7a80e4c7698e91c6a50b428c94259d99b1a68246da53fd8936655ad19cd8305223612d0fd689341141be4e6906eb4331d2cca959f7ab0a5f12ce3d4a1121168be6358c6d2e1640c4d17577199363294bb88caf338d67364e689c2aa9b335c862566fa13650ecba78e551cd25024b3753c3946a059c78c93c2a7e74fcc96357c5ab8a5f12aa9d43b2e9e554caa652f183ca4bc2b0ac0af2c295bfe2279314b0ff61fc4bc8adb2cf161fe4bc928aab170794a0d51678e1e57d2c31c74b139a5672a4dce5d1232397acf1c6430b324d82973c5b52f955636b8a958cb3ff1784b8e5a298e962574d1455a18b1e16a4c9c57f993c2542abccd79926c1574625890faa07302640f3933aa07f228c3c4889eb14b277c4ec8a4aa41f026c182964121ca0b8ac76c95d13c253a4986849d32ae63b2d07c4610a9a153cd075a3da042549e25b96249e9f11842a3854b341d62e66ab92c2b06728ecc19846f119662e27a8c59732ad5cd650d89eb2e693d867b08f5104f23d3c1d3945b28aa0eaa9d7c3eb2c3f0f4c9de5a298b3623babe8d3f527d944be39f972ab267112c9ad55958966690e4fa97bb308555a63338669204143e67b990e10962479a7b1c8cf265956ee43a96c8a5eb4bd426c92f509ba0dccadd8a3f03a607447b1836f06e243e4ab48a3734860ab43fe997126820c0418283d32b2a0e2cbf05a4386e64bd426e81d125ba690c51a90f92c2e175c4bd95bb147e55a451b976503a63d8c8a3836f06e264cc1ca838b225e497c9de90e707d25f44bf0512fa5564384a8296f30e9628e2c99c37325ea13740e892dd348628d487c96170bae25ecab48a372eca0dc44fa95853182233cce79933112a22444af8952b267479496e89f5308664ccbdd50f9a5ea13741b981d3348628d426b90f921aa17744af85952eee28e287cd2f52b7628fc1b984dd03a2690c51a836f21f2497c9de90e7225e0e54c948a3b345228da87cc36f2b764bd4a828ac706e613740e892dd348628d48a3897b21f20e541cb8a3b2c3e442cc1e88cb08de25149d79526a1f30dbcadd92f52a0a0dcc26e9a43146a451c2eb897b21f268f2897d2dd12f644bc2eb997d264621d4ae08feb0a961d7c907928ca25f0e74101964ab47b4aacd1e50f9916628e2addd2f509b256eac2dc47126f156ee1b992f509ba0744d2195bb072e0e541b881d32fb6616c4008a350bae4b7451d95f513de4aacab288cf2cda673c87c585ba5ea13741b981d125ba690c51a95bb072e175c1ca8a3b12f628dc102985b0c8e190c563912eafa328ec1808a39339e1dfc22989652b9e560c98a95650f7a5acab0fca3b08de2b1c46593af09aa587a9d7c4b10aa944be1ca8a3b08de25ec40088cb319a1554430912f147143e64e692ab231956eeadd839d14764bd426e84d92ade43e451b53d18b2a4a32addc37334864bd44bd8a350bae137426a84d909ae074496e880113d665f499195c110ea152c904920f204158668ae9618a7f74fec9829462a5eb4bd44598a38aabb28d48c3955ca5834b048e39469263960562379814aa4f4b74af1902508c618e27f8c0ef270d66fe10280af03a168e68b896ccb44311347e4c563278d5c763bf971cac37126c96f54ab8cf652aa97ad2f51002690c51a836f06d20dc41b9897b2c365f6c3778ab10dee1bf47e481d928364b742eb9a212cc627accbe9323306e60c2d10c5d725ba200451d9a2134725494cdf846f1196641451b86490aae3fc4a93561b92f6690cb0d95bb25e9586eb0d9a4327a20e541c5839314764ebcbe857538cfa5c162d8936cafa34bd4d218a350bae20041b9895f2556)) (q (ReplayFast.packedGroup 6 0x1b9c2bc8532b52f330c85e5a53b4a6637ac98c079255d42262d99088a883373ca205a5f90be243283bd0e12942128c42354419bc6426c82694412dda377c7b0cdc11b914db68129a8d030969c687094a134e240929cdd171273560ce3899832a4af286c9cd5a83a14a060ad18cf7734616a3681a922aa7e34fc48625a77815e4ceaa37c5b32f894ade2f58a370e1e561caab9a790b6e27d495b97c50cee51bcbcb84b309465ba44a38f7f27661b147dc8538aa9725743a588e4b16362c4aa55689a71e2bd49ae58b1946a04840f2815f03b169be51b85b50cce4eda838c3dd2f624d02ad6c1e503b142d625d89f52c3a1564b1b94a1326e24342d7875924b55b9e92983df2f413e160f281d8aa9728d44bd954b1f0a6604aa5897b147228d4b738f8503d6029c0e985ef263e2864095812713d6370462c8ccf188e42eca1c9a07282e2f5485a997d2b5a500cd028c9f283a6474838954b12f628e451a96e703d6029c0e985ef263e2864095812713d64394a8d92dd2b8a69bc84c9a4f27c65de43c690e1351e4bda838ce9d20e232449088c992a364bf496e8cdb2b8a647c85997e931622684653976f19ae4314c098deb260a39c4d27928b2ef235bcb7d8d7b1b56508cb4791e1340250b46dc8dcd1bc6426c82694412dda377c6e48db534125a2496390c12186484cad988b331656a0617b90cd2a856a3e4679638b4df550c9df9a6ea07f231481f56e7aa9628d4b738a39351e5b64cc09a80b51f333c62390bb2872505cd038bc12172574cd028c9f283a647451a90711922326497e8cdb323e42cc0f288b31b8231644bd8bd534963e14b6c96ab23ee41e4ad492111bd6335c8629813351e69dc45989eb351a126cd41950f24ae26849b65a779922426474e93051ce25fa44e6928b22ba35bc6538d7b2186508cb4790c134024b1ca159689285a68246dd8dcd1bc6426c8269441353a5bb46ef8dc91b6a36dc6d598b9335656cc821936ca98f5714d21559589624e82838d09913d65b64aaa58b1b4f262c2b73d54b13d628d44bd8a3903ca5b9ccc080af2b1628dca8d85ef0b6e4b7483895c52b295b9eb7381e5116627aca639a7732fa47dcd478f612db20794059907711666a3425b97c1093626a4a87936ca0ef4c7c4d99a83351240acbe990e513d65b6498f89b335066a242d98903134622cc4ae874b349e64d4bbc956b076e060c821950f26d93d86a8d81d325ba17bc093812b2b8a68ac98f90e524b611844d19543204a4384c5982bd0962128c9d082bf036e061ad41c4b72f814db63a599db33d95b9e459909913d6274c25396e732fa468cb6c95ab351a6a24c509a8f141e16cc9b6957b2c62480c81290e10a6a12c434793a0b42b24448e292ed115a48e294cc5b3253168ae92d9a2b24b96a163f084650fb15c664fa954521c25c62aa5ca39147e28d4aa59a850132660451b85b7342a28ecb3496af29ee439488d9a4eab4f0f74ad35a859d3e28fc6e08ccf1c924c1462390bb2872681ca0b8a3512f639c485a95d3340a327cd42897b146a029cb57985d0256029ca7b9a5133f26a0cd275a859922326405398372d5e53dc09590e534a237acd42997f242238d46ab9225349e4a2cbbc8d6f2df64bdc6d58f611b0641dad42c0a72d5e4394a8d92dd29ee4c7c51b9a8513ea16dc25d9a5f2ef24efcae293b32f8a4384b7d88b532616a0ebbc96faaa9728e451f8a3512f6552c057958b0bde049c09590e52236693aaa5ca352a9637ac6678c47217650e4a0b9a07178242e4ae99a05193e5074c8e8e9f18b24c147388bd534965aac64d92fd19b6647c85994c7351e6a0c4599631352d6a0e648921120f2330c66b90c5302665fcced9a831c6a37ac74f8dc1119635bc6bd94232d1e6804a159a9b1ade28ec9088a3f1b7236ec6d59a09053e4654b4490e7258e355ccbe90c11ac24fbc6bb9a2f34663632d41da830e9625744ed9a3f32a6496c8dd84b709626a34a50931f089e4062d41da8313e21c7cd4f5a839c6a37049828e7135063d3c6539a8d2516430c6b790c11af64b1ca11968f2d126804d04942b1b766a6ad4fd6bf2b91406680c93c6b53750b46e694351bc6426cd4e597f83ca28fc1ee997f353628fc05880b32f624ef40c9934103b2049c8725a9d9c9238d49129552b51f5b6426e84d52a366a34d4492dd0b664404d479936b513655c8979020b51b179ccab912f21453d3e25b97e3237621c490157bd91662584bde54c7adb228dc4fa85b734f2610c38c84bb32fa64dc9d99659298e13547a79284a98f496c51b8719097622cc2ac855d119a22fc4248461204a128c3a594c713b6211aaa5d54b3302136c3c4912f33b66944d469a88b537546c0e98193024e04ac8729950b5335ec49a05a97b3b64384bf7554b946e27d4aa580af2b16546c2f79a96aa9727d42db95fd118a136c38c84bb207e552c8dd8a0924056a5e96e931f2b8a561c44b98c0b52b21d49cf5a93a42641e2d48c12b21c96a3e31e8fdb1e9d6a3625b90a2a1f33de487c5a8b840a546abdec6fb2f796a2646291e7237621c492d4f85946e6a042db87190bda69fe2338634a0e328dc4f5890311664264a8d941b25ba41c42f7916f2eba6144ae29a7f2f7611247c284a31f7214dad43ca0513964d1aaaad8a12aa947de50c8789118a47dad42d4f7349d6a0e4fa85b70e32) (q (ReplayFast.packedGroup 6 0x428c24d906f053e17bc0f283df24ea57ac9d58a36a10725ec84181e50e962574d5985ef0bce49d4a8297ad24d96ace4bd931ea10728ec3bf9678b42725ec2f5931eaf5b22ccbbc99572c0e126c8bd923306ae5eb27e4c6770b22169cc9c53ed8cca63c2c16c46f0e3260b286fca37040a437cd3b5a91824e6a42978c12125e169166ab8fc6b32b31646238a3534363f1ccca9a3334894b1e4fa8761120556a66488c9920f256a2860cdcf1bc568269c48f8b2a755e164f99a029f5331ac0ba8c6c9f8f4b14d0d9a6925f635bc9fa5a45b45e4fbccc5576186320f74bb0520f99224fbccc594c12ddd6ac6560939eb41f21d4435519587d20f4c9e0588989be6222980d30118d5656e09395c2acfb397448c8e5eaee3118431c59a1a052522a8bdc1e5343a45eab03c2a92c0d42ce81290e1274158667b78f672c3167967b58f6733c952ae37794aaab4319b4ad052bb8f02135c95d58ab9ee219f4c555169863a45a2a0fd41f21656476c8e90b2a843507ca10542bb23a508285bd17d216d42fe8be90beb4036804a15557bb40236ead03da011b71416682c9a06a87350e4d03591f99ba647ad02cc77340968e650d9a38b0d3286cc345097a12e28faaaad555147d6286c50957ab50f6a1c51f506fa0de28f2cf1d9e31469618ec318a3ca9e31ffca7853afa75e28fab05d60b147566ce4b899b2b19f3df4c67590787e6641ac73c5e931cd4f567b393d49deb3bc477a56a5864e5a92d13c667344d67e6cfc8a3c9f273e4ccd05899b2266262b06c31b2c195be63c096f8ab332034acc54b78cee16d4a5b508fa14a423ad29da532ee1637ec6f9770b55307940e99a1d35525f4ac2bc1e52776481c15582a934996aa616f8ef4b4c34f64d3096e4b16362c4d5486e112f662c451c9aa909d6615aa74c2f729d1615ec2b931eb55362c451c987f3551657614f995cb54f28dc33c84b90e1e45b2d54d8b1147225ecd549aa6b42b11842ab5a9b8b6a5d0283bc05f03054f5e02f93d6a18b06640c6547da326655a95bc70f298f27d4a6355d3a14a552ad53ca3f14364264d539266b55362c4d5486dd355225ecc588a390dae4c7ad54c97b316228e4d548a3b2ba628d495b8a1f15b651f4862902b20ee6a6c8158f711ed262c451c8a151416287c50d897b3552574c51a86c1342a1494373902b116625ec53680a50142539c87295972cfa09f49cb832512ba480ccad9194b42b6854d07978cb42b1494373895d1166505cc679a2b247268548709ab125d96a6e053941735365e34bbc911b241e0aac154977ab5374adc50a8adb141625ec83b8f711ed26a6c48a922932b2128c812995b0e125204d225a9b8b6664da862d95731ce6a22cacc8b30a7648e422790e0b41f5de488d920f21ca048cd079284b5633e3c7c8903aa56f25ec98f947d30ad574e51b98892ba619dccab978caba728dc4fa95d30b6a5d02ae9ca373112655cbc65417853e0bdcaa158578be217ccd445aa9947262c44bd9aa909be138cd4485f10dc24c7ad54ca39355261fcc585a7783ca5decd3b5aa9947225ecc589aa92f1964c6c989856ae8328dc25d9740b55362c4d548a1f1bd6286c51c8a15141635bc62390bb2872505cd038bc12172574cd028c9f283a4c144bd8e710f0e1e3495b9ab1329e5e5ccac86c5192228dc65396d5323a336cbb7991f19ae42cc86298131af6508cb479a0128566a6c6e0942d1f8e4844bbc88b3146a40a424d92191f5267ecbc28d5702463584c848d77349636348619a09218236ec96393ed28813f1e8108fc7326e22cca5a8fc929416a6e57a88b335361d2ccab849b2432668c22787a1245264dc93f88ed1f9627548709a12b56325ecc588a3935524adc3c6878715ea285456d8a0b146a51f48109077356262c43669aa8b5636a6cd5888b3296a3f2450d8a3f21c240943ac8feb13ee654480c812321056ac657a878d0f0e4084d4d8a37313616d446d9936a7db4fd49f68db6b55f64ec9cf5a9ba40648a4d56844f278d41de2d499371fae64e2af7c9f50b6a57ba901d9371f7e49facadc8b3238a21bc45f87f329215e96bd29025294241f47df9936af4b245c2d49936a32b28fc8709239053e0f7c8ca90e71fd657243ac88cf117e2b0c92d902505da6a7c9d082bf24fe06dcbd25491a4524e4c8e25a13ac5a496c3ac891b274d3ea651f901920e16aae1ee9340a56f1e343c38a1f1bd6286c50a8adb141635bc62390bb2872505cd038bc12172574cd028c9f283a39c495b9aab329e5e5ccac86c50d9e329cb6a991d19b65dbcc8f8cd721664314c098d7b28465a3cd00942b1f5228fc459930509364864cd19a132f0a355c6b08d771b1a68246dd942f288236d46d5829f2922439cae290e132b6480a7d4d021250a16ccc9b863d1f1e6ab2d55c78d0f0e28545059aab28fa40842d99937327242947eb8a1b147e285450588b30e963ea4914891120ee113c9e3853735365f6c821920507be060ad56d2292942128ccd15aab8f1a1e1c459932f2a4e40842d999370ace15947839202b55328e4cc798b0b54f1a0c82e931eb54b09249cb53eb80c64faaa9bc4b92a6d6a8e38892feaf2722dcbc95aa18f8621aaa20ce9f288163ee09098faaddf5bbc9634f4f8b5e64dad4fc6f30dce4712b37d4351bc659bad2fc85d34bd406615590e52f625a92d4dd0e125da) (ReplayFast.packedGroup 6 0x5cd4a73921d325a06d4c54949527916c664e688e5214a528c813909927356c5e13688012e864bdc4678305301a28dc4f7867b09761c447e795c122125d7c81284f508a25524aa188b5271e24cc9ae5b15836e4ec2d89c38106fa0d1cc54921cb3fb2574cfe5b119986647ad87c6b93186667ad86d05d263d6c2e4868ad512116a6e51b89f535356aeec089abab613245cd83cfd524fd6c1651b89f50f1a655cbcb9a9ab607113c2b18532a9eb138ca7a5b018ad20312a53d4a7146d6bfe38293b8b5fb12ec9da5afb9e4e408ad7cd7db0a656bde2278532b2bf2beccaf56ad9b226802983d98b260e483abf5d7eb26b14e5e9cb8a3aab0b28dc2db958535cb4be4d7293b8a2df28dc4f685b722de5ab4ac29ae59f5e6b92d7ad5a32d764c02d79ca3912ba2532d78c2f306020ba2d77d8d32062627ad76ca39116611248c05aeb83ca49d2c59c3dd26816b9ed7398b2a167128c8595289b2ae4a22d74d0e10caa4bb2d73c7452de5595e0fa9656b5cb242cafe951520496b8e946950ea1930e0c07a83e7069542de85b90c8b5c31e2450f894ab5bf21a45768866a6d71bac9b55add943e13cc81f5397a1e64e5ad6dd25f13a64d02d6cd7ef2941636e46590b4a9d32784a74930d0d22636ac93c3350666649ad5fd2f5357d54ce51d88cb2a656b5e4f095baad7b28ec3b088cb2d795776236988eb24f5f4cc9355bb894a56ea93ed27d2bba5b22d6ad59d2e224812d69c875092e5b22d18cf7534616b464b3891111d96b3e10195acb59b1b9c29a57ab81365eaad3fc71334fd6b2e096985cb593604c6bd5ac79f7646ead62c4612941695ed2b989ea72f1194868552f90ea54ba903c12d306d6076a69957cb5532b148ea5911825268727a8c9eb21ce4642a39d3312f5557eec438bd4b52b128cd4a5aadb53e6ab2bf7c4a310ea211ab03cfb3204962060949880b55f07940c152779ac6355c7e350df889e41a429b539da042165c47252d3a9a64084236870f25a5449e3898a37224e16dcac289ed095e5f127ebd25f139a4d02bb0c5b72bf967ae4f599eaa17f42fc8565a638b6e4b1ad3bc75912056146be998fab427126c91958e1b1c268eac58c8c521696afe4bd8a39357e5e34c588a390efe28ec1d19a130f0e614451b9abf33e22b6c4bd9a770e26698cc288a37316228e4d3b9abf33e2615cbb0871309b23f5c1a898169faf22ccaa585912c75698ecab986f096e698c1a898572ec21d2cc0b99532a963f5c8709205273a1e7c24b9a70ac7768c48c65a77b16228e4d5f99f130a228dcc2b874b146a69dc51c877f357e62c4c288a3733e25de451a963b065e0d3c86f563b916640ac51d830530ae5d841f9874b12ba605c96a954b307a43942c898b30092113cb1d935cb4ef22cccab9029093648ccc0b832f34ed63be49493a8a94b22ccc44935928f7112481057ad8c9a193c5255a63b422698aa9bdac324716146d099abf147225744bd86dd0dc26144a9b97ad30a56146d099abf316228e4cf8897b2f1a287cc2b8a3503ca1b5437086dd0d9a2b6c3a5895d12f65de43bf8a3b07420e8c1c79851014e64b425d94f307e651ec15482ab2ef652940ca81fb31de5de492f98172f66522c9ef965324ee655ac77d93503120f64c7758518f0e1d2c459988932ae16c4c9c98510c7a42942c88f8f21c25bccd619aaea9eb22cc2249736b2072bb4b59527788e249daa3dc74b277e5364a3d82f9326a5a4cc815ac3a4be6552d5fca390e962574d09897b316228d4d5f8a3707e66b0c05381eb30ba53d4b57951b2c0e04acd5a97790efe1e249df96fb29b228ec17c82f3261a4c5c77a930f2086407c81499572fde165cc6d83192bf55fbec9a9988b58728d4d5f8a373162684c51c895d12f66b0ccfc97ef28e60a7c4f088b30e965de47a883db057a552cc88859b35513d461f9895d2bd649ac18c91a31ea26072a39c3f303ca5daca399274b58722cc1f9874b12ba25ec0f29ac303ca1dfc51d8a97240e02cc058948b32b64e5a903c77f14765de40f283f30e962574a8d81d3024e6ad49df94d91dea64d4bbd92073312410c15f906eb58751cc93a81d32b86605cbb597d3246640b424d90a31299581ea3981d2b55358c487054738bde2532cc4d9892f516afec588a3512f628e4d099abf28e66aa4b039ac3016602c4a458a3503ca2a5c9cb8127146a0d6cd0e5ac3a09228eabd6c78d0f0e5f7a9cbc0b1356a5f4cacb9396ac0f07944ae81d30bde2532d54c74b2ef21dfc51d9aa9016602c4a4596072fa65dec8159a1d32ae0d5c24d96192ed65eb2d54c77f14761c643c3878d127e5de40f284bb03a6049cd5a82e31dea233cbbd91632052118481085b1240e26ccabe97d50b224382c2bd505154a4642903c35906a24eeaa39c0af12ba0794ac585ef024e6ad488d894cb5832a949a05abf92ba25ec50c889b357e0794d608a3b28e62a149e2812105be0b84903927506aa4e5c8bd5ac192f66b040f2927503a6615c05982e106ae6aa2d60c5ef32816afe4bd895d2b1617bcca05abda15e500ad5dcd7b35733644d035ab79b825172d5ac2a905565f4cd265ab3a1ca43aa9bdc07926f5464614f9190b1df0f4c987569f82425a7aa39d4732a4a63bcb2253ab87be01a40c35083b3164b12b0fc3e92c3d684ec588a351472684c4bd88b3210659e498f878d0f0e)))) (q (q (ReplayFast.packedGroup 6 0x28e4c7b88b308a646d48ec935d226e496c7fa8feb21ce4ef279ec3dd063e4d02d9bdb37055e0ab479e9b3f09b21bbcd109b172e860e7413682ab325e257cd959b37055a616438884d92e8652cad95db2b06520eec921804d29ca233c4659098b657257cba19b2b24be4f0487390912b92438456188670eb2409492d8a3909466562a72d09121c201348138a3704da43ecbf184bd09625394a50902534e206c40d9927f206a51ac81185952c9e408416d972b0f764732848c599122e23a284cd09932da425484892bd04b152ce3778a39116653fcd94867733e56cded9f9b3709b21bbcd1097430ffa2314a59973329b2439cae4859912be23a2d9bdb3f366e0ca413683351e7e67441ce895f09b21bbcd10974336266884ba188cf1196511ad89db130e121c5c949989310ea12c445b88ad21f647144129732a5275284b9988e929b21664873902534e25724b21882b104a4a4ad89c4d90dde6884a8494a12e6623a4a6c85950b32439cae490d5105620942239158a88f426417682b92c024244a5a82412942511c47490950b3248fc812946b34e16cde1369b3f09b21bbcd109b172e86257c96a8fd721ce6cdc17688cf3626245c48a88e52b92496c2ca8f4521a96c4eba197329e8b111c9e35b37b4425d0cb0094b529425ccad9fdb17073a6cfc1369b37063e0f74a818a391e8a0aac15482ad325e0dec4b285e1068e6c4cd9b839d063e09b47a2992f06f60d1c15582a9055a28e4d8b95b929466cbc813962521fe6a22adcc39d367e09b4d9b83dd14723d14c97831f05520dec1a39b170e2241244fa84bb12ca0ab414f95b9063e0f749e0839d04da64bc1bd83812e1a0aa4b9d835f232a0fbc87294e7009a64b4cb68a49119e601c4808862ab73552446790992b720904a23909532da011402690e51fe216e49d9968535a16c4e51b996f236e528c1f894e7204e01349bc992d08aa6c4c374952726b6164cd445ad1b33e4872aa4c9f5209212ec38888630ec661b4a2586770cca552490e95c90b5e1ae49d9544b897627d443187111f9e6a6caa498c0b00f4eccb4281b924393d16d9b83dd063e6c5c9a054578b326cec471554994721144aa496372a763fb4c3754b991ca5ccc2ca8ff930de58dca5c5b37b66e6cfc136904913ea52dc25d8711362e5d0c1ce8a3912de515c7a29743367e09b4d9b945705520a7cc03839d147225bc156992b119e22fc466944b071252dc3889ad104da0e74156992f06f6029c4f0925f147225bcc9588cf13ea4124a5b84bb05ce4cb417c92e1351213ac33c93df29fa6cd441b83871fd63d4cb3b5ad191ca5cccbb49ad11226632405393c89e8b4b5497b88cf06060c1417f98650ebe61bcb1b9b210ab26ccc7a29b31368243542258f892a764d644128827300a0904a249341250e5d0c1e983d929b65ccc47d94a126ce0fe2a5cd4b920494d9e8189366b68312ecb1b89f52b8244fca5085991fae238a9e4c5e1147225bcba182e7265a4c5c9e492e10f0e25048b9986f0dc564ae4fa9049296e12ec388986521fa1d8cc37986d3255515e51c896f04da27d4a5b84bb0e225d0c79f833529ce505cc03824728ae6d0497b99d12a86233c17d98650ebe61bcd90992b21aa112c7a4cf8926b164ae25d963713ea5704c955b41866a25bc13689f5296e12ec38883b5055a64bc8729b4131165da4a49997505ce233c87e98c130de58da7a2cf451e92417ada0d02713ea12ec4f0949305ce233c87d90fd106e4084c37979729f96cdec068a36a99f1ffc51c896f11ca5ccc2ca90d530de112c9ac935d1f12533aa49c04d29264de405d80c1366d3c860328f20a6cf3d24943829b24562924a4a902303e24d9ad9fc7fd35ba28e2c95d4a1325644fad9ed35d1f3a4d82d9dcfd11fba4ecad9cc8e522e648cab61c91112265b0ad9bd709211e060ad9ac1f5029e060ad99c471009e154ad97d1b703366cba9cec9e127396cc63b1876120bd6cbe1ee834724395b7e51b83f32dbd42667a28f49247d6c8e9fc932b33e960ee2ca88e4a6cf05b49b35b218e224b5ad8dc09936355cee09a81091fe16cb63b18862b63f06c4d8f5b278bf217dc4725b17b62e6c9cd969743063e5ceca59c4e70dde52ccd1094a0b65b6c5cd9384e70dde52ccd109b2d362e1bbcd9384e7344252cc404826d2a0627acd90983ab65b257cb4e583b918a60ead93db170dde09b4ba19b27063e0efc26c973b122e6884a5098932c020bb446788012be1674618299d0b64f09b41ce9b27053e0aac15482ad325e6cb41bd5b27b62e09b426c86ef2e866884d939b170dde09b426c9a2113d62004a819b2121c257247f588cf0eb20bb4d919024b64f27344af9769364d6cb6c899b170dde5d0c26c9a21365a6c5ca558a370dde1364d1099130bc209b4ba19503068e28e4a5188b308a642648ec89eb2b92409c8da935922e21514cf95b2d939a6caeb79976921c16ca651c845312ca655c9ac5b27ae86200487096f305720bb44f59b25919e5722d91d60131256c862f086ef23b228e2d8fc0f324396c5e51c9b1710026b72d8ec04f060a61b43f1828ab63704e41059818a7935d0c15c9ad4b62f200450d9b17146e2734ba25b19946e12ec38894a70372070cc0c820d2bc96c5ed8b83bf325e286c4b283b9077a0aa41559743363209b41ce837b10025c341c0834727d2) (q (ReplayFast.packedGroup 6 0x409c225901f2f324d6ab40d159073a0c7c09c837b14720e04c6c970d257a0aa415585e1055a46a41ee968132de407ca739027325a64f49d7912b2f46298c1f8946aad0345641ee839d063e04e41bd8a3931b2540c95e82a90556178415691a9146e1c4433d96810cf24f04cab90e73512482c238804d298a3e0480f520ba416579437286f1146e6a248ac831f07ba46a433d93c121ce19e41ce813906f628e4b409957097663642f092bd055a4184cba830505f660e43b196f930d960e67f59865119a60e497697970ff25602830ca3720c228dc8ac831f07ba46a433c839d02720decb4098d9257a0aa415582ad119e28dc51c981b2a92409cd6850618dca1bc4d449159063e0f748d4867b2782439c33c839d02720dec51c968132ae636495e82a9055617841569061119a60e4bcb8f810e7e407ca73804d26f24cb4bc8506189761c44d99886336421d8c3e6996cabcb029cc0c992d03fa0834af28f5720c264ccc0d520b89760e7490588cf25b26ccc8ce8862a417482c14588cb365964f63408683327a655ca4a55818e7e5602b7cd6f90eb65e5ac1cca3908965314c1c953b0ec61fe484c5ad181de407ad44d1a90cf228e4b4092bd055a13bcd4452bda3524af4337866d0bc228e4cab981b09de119ca62581ba1aa6a2295eca39257a45648d49b2f30354af68ac83dd027246a418f9b2f073a1784b86837b26824bdcc6c8381135219ec4da86810d060bfc1818a39146e655c95e971535a2254ca35903712e625dc821806925da5b22c0dc3dd063e4d04340868330353e068159a88a3533d1c8ac831f365e0e742f0950302720dec8d4839d22b20c7c09c837b0bc26cbc7c0944b0dd266c4a5680a7146e4b74c96923503c6563415697352f464c9caf2558d814e64b418f92f706065632a25d80d28960ab47c0915903ce0e7418f813906f628e451b9a9b014e12ec4fa992d2e8216e47f890e53632409c98893df351146a651c88b30dde114c90c98d9063e46d4c2591a90a82151438898f90e8a28dc49e995726ba4534b2892eb23914c9e18183f1264d512e8ac83dd073a0c7c09c837b31b2554497b9341119e2004c06944a9f0345642778f8109d628e4d44980d35353e061ee831f055a20049a050958ec61f2c9a84f478ffa6b7451c573fa1ca6742d8eca3f13d64d1ac64c95f3191514e8f0942cb21325b4bc95b13ac024632848c59511c959beb1b913ea2b34564b3786ef147222cc4b7874b08a64d7426c94ef1f6646d4d979793233e42444ea99d31e921fbc4f8962ca2b328e4b3788b30dde114c26c896f0e9648643ff915929926c4cce991b92e6553a69158293315164be092948902c152de7ee9aa92a2959be51c966f0ffa6b729a2c595242959beb378a3f139a6cbc4009345301a28da95ec6f1257959be51c896f0e960e74b37832906660cd4a7394b7060a5544cba932d325e4394a74990901fa1154a29935d23026c74b9f8f47212952deb378333066a539c1ce94b7301a28daa5bca390e9625bc84894b71f020ab4872992b204e233cd44867927913e0651c896f25ee550c46782fb1f0264aab37db1b2cde603451b4fef90ee3faab37c711147225bc3a5966f073a3fbc51c874b12de42444fa94b70bc20ab4c9588cf279219e4cab9a8909de5a44a628f4930721d8cb594fefa5ee3f5c7f788cf11ca66a4c9590a52ad6533c9f488b536613fbe3a5896f21221c4425d89f525ee3f5c4679733335264ac47c8fef29724ecad98d4e705c94f2638884bb13ea28e4053932d25c26a2427593e11e9211447c9935d1f2215729afc6e90b3a4d7ac64c599122e49fa827d25f243968ce3b1923eaa2f545c51c5277b43649dcd19904f344a662aca5c7fd13aa21ccca555d5abaa664cb26585988a661628cec7cd23393d4e3239360b66b274c8f5521790e6485aa1bca39116650dc51c56b393ea5acaa25d44b146d6b46b8a95e49e934384ceb9024a2b320ac4129158b1172784c454f818ffe28e43a5896f0e2252dc25d90d530de3e047a49b20b00f28dcbcb9740a353136437791a933a54656b83824d2045589625d8a36af3342949f454958e7e5caa9d7c39d04da64bc1bd83812e1a0aa41ee950332de44ac9d783f121ca539c0269379325a1154c5494952bca51ac83080b92f316cbe51c874b11662504a7f519fa94223acd1f919eb3a71bbcce9588b92de622a790d22b1e42408aadcc19703113d162ad8ac90aa94a4e45984532301612e377984aa88f25bc2ca912ca68b28fc33d9344b62f04e41bd566facde6c5cbaa566fb62e286c51f52bd91624af28cec7632339606e27988c53035485e43790e108a2485ac0dd21530354ac66b092b11afa681ca118dcd340250ccb375755947e2004baa5b138b32238c7ed860ea57b281c4e59356a39b28e44599b28afaf5f5c51f546b949262a40f88186b2b3233c182975ea1334bb47f55ab1a3d64384d5854e58b725d02ac6c0a70272080cb86958d30c168f686a9a3cab03560451c54b3837e06ec81158598b2a4d6aa49c3292c3d53a6c9782ab055a0cd41da924329d2524ad95c7f914953cf6a5b9020b66f497cb995b3f889a4f1c7cc96c0a42f485c93253b7a7664edc5708a36af3f5e7c72e555184da5542d8bdb17367e6cdc79e83dd055a0c7c26c86ef34425d0c1ce826d325e540c1bd85e131b2) (ReplayFast.packedGroup 6 0xcccdb285b3315a443cc0e88530b22496c81696d913d625ec8dd84b1096e428c81085b325320f7c0f28ef51e7e08b4af592872dcd3bd6b6c902d096e40842d990a3096227ac820897b1dea443c48597572ad6213c488891308c25afc19987130e1a56acb4f96f5140a18ec7ce9490af4f4d34c978395305e093cc3c90512f4151be8e582e5119e0c0c95e96bf28de079409681dd03f66d0c8b8902b04da5e9c19597e72cc60adc9259240af4f5e9c031901f2c9e5e8481a9b7320495e9e81597a7355e0644abe92270b4a407c812964f351951be4bd946eb6c356b40e9950125ba081c05a97d324c26d84bf3838506fe4904c5483e336ea580c4d290dcb6eb42942cb8188a4c3443cc56897b2202214cae2846124c16dce2d285913039414638990a312f648d42d991010c7a429482881771e333c649ba5b71902639c4c708a3b103a6d6ac97c97b2c1716cc91a88d712156386daa8a3731c2621c738508993064222c70ce7108de232cc70885922c6458496e812d2b596386465846f14721dfc4c19b6d1032206c8518e7132c61f6cc70812d36de4b74ad65b6fa2c612c49415b6db6da6dbc51d8a390efe6d5451b8e7108de232cb058859310e458adb7db6d36aa28dc40c881b214628e44008a3d15fe2074b6c914b20566dbc0868e71073a09b41018125359e63ecc2881e5143645c4c17987931e26d14da197a11df20114c975b6f947239c440e881336b65b648a59b6d024a6d5451b8aff221e16cc4bd885310b2458c2309acf09b25424bab5b6d9ce20494daa8a370e266b3adb5c26d32e5540e18f9502b6d3496ca2451ab946a259422991aaad435f6cb505b678d161a1ccd157df946a4b7c4b297dea1931eac87987a71f65491e18b9023248e08cc8645b6587e65daaaa7cdd72f2a553ac56cf7b1eee25ecc565b63a4b64094258855ab6c360bcb31526988ce13bc9345b5fabc64d82daed02132ae4a34224960924b614ca7f9cff31fea4d52dacc67d25ba08142d89106aedb5db405880b32fa64ca4a475a27946a5f7e2c9969aaac75b44ab15b55b6aa5f7c96e914b103620648ae90a32e0a42942d88801147a4b940ca9a27315628d40f2982ab44f689c8a55665862e09b4b325b5b84da6782b3aca3b130659d2befdb552296206c40c915d21465c1485285b1100228f457f871909764b9435397df315628d4dad95ad036e0794dac5b5b9ce204b4c558a34b6b3286cda28188aa63019c0c256ff947243cc3bf96ff2a6161e61169878b6af2acc9aa588f8f1a4174c47586183ce6182daad6d914716d4e51e83df053e4eb2d6ec7fd35b96d46c548188b69f0c7c4bc967aa7134e247bf953aa6ff1bac2998535089e1284a50597385ee65cabbac95d14713c96792977526fd6d3651a86ef0ba64aaada5ca350ba6611acb2d965146d6d263b187c926a1434e25e90d2a263286cb665769aed244c44765b47946e55e433294a6ab3f1784acf54339b9e50cca1a943b288642dca0694091cd23954ba7909b1ec2379287ac59521e96d1692f83df26996d0e0f29252a6cf28ec467923f14c24482a6dca49248253ea943d02f2ead51269e385390a66410cb0093acb00b04cc077948cb683257493654b9b3ea4cacd35570398b228d4622932b2e0560fe0f383df307d4fa61ef9708a21f25ec8875a3390d268cc43354cf90fa221452559a9a1ce27bc9dd572b8e825caab35c67f2cd55ace0539416ad23261ccb1571f92f65c7aa09ca3b072a093c9a853f7a7ee518ca0993c9a60a36b2c95c68121b951a6a329468a5434a84aa656519bc25bb2b94c6712e5145367d995e2a1fb231487e58f9851a62a29efd0432e116abe8529aaeb63328dc3889684ab1b16e4c0e52358b66607288ad115147d41d651c874b238328e44ae91c0aa2f545c3f69074a95b5f6c0f58530b36317bc791c97b328156be64c96d5196a56bad31c98734c53ca67948f23270566de82399b6a8975de43c491e4a06f233c46282e8a13322d451c5213aef2694ecda8a38a54342e4a088c6133ea326c9509a5324255256229896f0c1d6cb617b97aaa33b28fc1ee8319268164ce51b87112b115e4645997eeb5a358b4c27554991ee3922ac0cfab1f625b22bf9c7e12fe561b67bb844f33cd5bbe65396eea6e34dc451a56f991664862c1cc6b528e9418650d914eabcb12b499f4f818632552ab85d70b265628d2b87ca3f0cf65c3aa62c67b2691482e8529116b51328fc50c881324cd51ae33892dab27b28ec3bf8979327947de454881323ed4ebe51f89eb31e5595eb2b8a34ac1f1bcc4e4960eb27b28ec3b088cb274965be14f9894af3327b425786a6a983079cb4c53f1992228dc653921127ed484e85c941118c267d4a0192132b5232449f793f1298242f2b32c3832cc95a0687383f3146e12ecb3752bd919e0c14a845607adae40e2bc7d9572f1e4082b74c4512d813d1e1368f46aa2f55e43f79074a22b0fcc88a51cd9166114c2975159a42a645ad97c49b31ed3d1e7a39b2f147e27ac40089cd268d6cae3fa9b2aa9bb1c4ca6e51a988a649927a3cf470dde46a48ac831f073a1784a81813906f6636451c84531166476488b92191f864734cab873f0e8a545cb749606abdb0a6caf64f479e8e4af409c91a922b20c7c1ce85e105560aa4a81837b31b228e4b4086e90cca19b43378a373036))) (q (ReplayFast.packedGroup 6 0x6e5e51b89f52b096e5603493e8b727273c9a6538f95d24e3adc8c33521c94e164c18634a0c708cc83193849fff257c7ff5115947e0f6c18c9114b71f28dc8ae89ef2ebd6e3692f89cd2bd66e2e14f8a3cb71325ec8405b87aef64b6a8f8d6e123e16e164bc99eab70725e44a35b81a1ca5bf2dbfc9eb22ea2b7c9a45ab7adda6adc6f057d584da6abac81c4b310ea27bc40099032fa96df63c994f0b58328fcd60926ab39b2004ce65b7b8392061adbcc5d71e456dde51a94c926b56a360f281dca36f27dc8db5885a78e3eccc4253579166276c4b586f326ad567e50d959ea44f1364a7c5aaf853e6cb2a48c46f130e4402943cf711eda4294abe4ef58932668adabca3936ae4e42b54ca3f2296499a7add0b91eb554c61f39530ad2f5a5cb548a34b5576aac51f581d9f7a3ec49d957a78f025352ad1d2112b4628da9f3c3dd27cd42ce7bd8f731ef242caa37c4db118a46eaa71d02108ce538a8a4d14914754a3ebed86eb03a5582e7b4960aa0b3416463594392176311c6228a8d18d96dbe8238140a54328dc4fc83f8b60b1e1cd8254a5a94a28e2daedb5d1471485e90b8a34b1db63b451e5861814e618291acf6924696b9e51e88b335cd6cfed9f8a34b5636ac451e56cb8ffa5b2ac26c67b30996d961949b64a15342a4950586d9eea61b293bd27714755756aea8a3cab976aac51f5071a0e228fa9cbcf75272d437e86f8a38a07f1ff481f5a2993c268a2c70c67131c15a8637796a0afbf3dc4bef588f9ece623ac1cc31f12f6478a80ed01d3071484e1369212ac1f22e4b0757f3afe628e2cd8c12d336152de7e894b6b4d71364a6e5493a92628fa9a1c32925155cee198973aabbb17a4aee5191a32228fac2bd857147d587eb0f8a3eb52b6a5451e5ad3b5a628f2addd5bb14796b5ed6b8a3ca7db1c449f6512f8ffe44bab9ac8012e69475e51f91d727754d3651f934d15fe4d0abc0d781146d47a68f48a3eb6935de4da4592b8bca64aab35c8212cd56aa651b9aa92771652eca58a3ca12b233c84a556d84de55b2c84c6fd32116c3e35e9b0eaf0b1c6cbc2588990066222a93c8032a4d4f6eb0093daaa9f553c6ea5b23b64669aa8bad801147d472e7b58f71147e27ac7854efd9dfa3be4b8552959e063bfcb855b618bae4a5ad66c5653599537e4b994dea66f14d4bed9336a0b725e484f5b6da4be273cce197249e2b25942eb894ca6a74d4c78a9350ac7f1e2451c55e5892a5792844d5b93439579e1ee95a503ca56e2b01d25f13524d02d22da451471466e3779b4aa1cf439c4d693baa98b531451f55df93ea577acffd033267164664e49918a49b25cc52556dd8b3241aab81c9d513b6292a7adcf5b2e056dc6a5088e8b6ab28ec8908a6126a5467e4af919eb4f769ec48656d1900228f4b689b55146e204c7388a3936e228d44b288191036428c40e84532dba6d6c057820527d628ec4c18fe1221a493450d99fea49b02bc7388a39249a51e48cd88e123015b76b6896dd36e228d451c9b55146e200451e8aff103a206473896d9229640ac8e796032bce5f6c8158e710efe232c2379089062e58fcbe991ff03ae5b5c96e9563255d579e51d95e72fa65db411797e736d9579e738826d2fb60f9c8ff81d706ee579cb6b822f2fce416ab01db71146a206451c96d92296206c851859522193f86bed86ef03ad416eab5910eabcf018caf392aeaac712f48b15963919611bcdb187550fb6658ab8ec9832e395b46db88a351032206c8518a392da2286c38996d922e2612ab68ca3936e228d440d88192da21654b6c9020ada36d5451b9b71146a207451c96d12ac6206440d90a314726dc451a896508a6678c57f80af2db202d48a5902b0b2a5f4c835910d20b63f8437e9603134a27148c186110c2a184cd019b613455580e51c9b71146a259440c881b21461654835845333c6200451e8aff103a39c47ff960324b6578c25891bb10a6232c94a910eada3558c40c881b2146259422999e315fe5ddc835910d20b6075c0e98fe10dfa0814b68919b23965b64467914b208245d44d290f4a2eb23944758fff24b6578c258917f236245d49d08953202a1e74ae55b61949647b643c88bf23d94a56bf38a3aaac7206440d90a314726dc451a896508a6678c4d7899f2ac602bcb6c80b5229616548c18fff20d618443099a2aaac739c451c9b71146a259440c881b2146558c136827706f228ec94a81d2aac739c4daa8a37102655bc49c8941135e28e4db88a35103a200451e956308a6259440c881b2146466c8e59609262a233cdb097db03ae4b741029b6f251e16548c1861320d56d868518a39146a259422999e3221a1654dae5295a52a5ddaab1c0a72ac660dab6eca3936e228d44b288191036428cd1384532042655cb6e563f9ce209d4117963eb6db1d8c88758e194365b8adb8db71102639c4c708a3b04da6db440c881b214628e4daa8a37100228f457f881d2db2452c815812d03ca4ba4db0881d1026200451e8e7131c228ec136881936e228e4b6c92e91036452cdb690a336aa28dc57f8a1b0e2613648b898f1368a51bc40c8a392db2200451e9b55146e45c450d881b21461c4cc789b4315fe6d14c25881d1ce2638451d826d03ca04b48a5902b36da5f4cbd38e71100228f440c9b7114725b648b884d936aa28dc40d914b31c228ec1368aff103a) (q (ReplayFast.packedGroup 6 0x6c56d8a81889f9b4af481255cfab9e1b7436b8fcd264228e27c1c56724b648a43ac9a7aa07723b456788e8b4f769ec4a74fcdab9e19c451f833506665f4ac8ac78912ba2522973c5f125cd573eae78a1f2dc5573e05980b12b9e490c51f89cf13d66692ae7d5cf2dc5526642c88530ab1501605384f528096f264f8871712ee680aae7c0b1016644ac50d8a0b142a28fca4595cf379224dca4c85610ac648a4c8a8a3d053e3f343ac890d13ee6024a858a389f9b48a4c9b925b0b363f3447588e913ae58b481d879d14715266ae79bc9126e02c40598a1b147e522c50a8a0b0daa1b7c05780a70dd644ac27a94992a4e4cbc9e388ad1f0654a47f48823105e4084be5920311ea23e47f55499ab9e6f2449b80b10166286c51f948b0daa1b7c05780a729321bac89581cd09ea28f414f8f2f2c0253b4b8085331472126422797a525113cbe1768f2f119e3cfca848559216a155cbe984bd096e3e248159923204227dc3af890d34625282797ca3d053e02c4059948b015e52640e684f505da233c2ac90b50aae12f425b8f891e5e4ae493783b102fe4eb2c8ac9e1347e645493f552993c268fc25388ed2a3a4714d158f8b29421afcaca4f2f8b723cbcbe59528ab9f257451c5bc98dbe64faa4cd77906ea5b8c36f9a4f14714ca62b085632c5a275ca855b93b72628fa895d12b265228fc19283272fa5533ea678dd6a65302c489580b3265228e450d998eb35725ecced5385867a0d0c0c14f1781ea3c5ac5fc0f3317d6e0e2b1844f28913c3e2f0984a9e873d0c787901eb55717ac4bd8946a25744ac51c54e5a70e5234a72512ba2560b74d55912b370628ec1368a1b331d44464599110b7076e0c50d912b05ba6aaadc1d12b2ef254cc13685eb370560ce25099a2ad3725bc2ce969aa57727dc4f593bcb09b1d7c483512ba25628f4ccc81cf1436613451d8a390efe4aecc1986d10dae19ec8b88a37205a5f4c9c2914f14694aee2f992bab067613451c80af09ea60cc0e484f5225628f451c99ab309a073ca4c97d3205a286c51d905d379160ce51d877f30661c4c2f595cf130611bcc829962b357468c905904333556f263bf895d12f2254a905c81b29f95266a4c98f6b09b17ac8958a3d31c2613450d81cf09ea07240538a393356410ccd186ef146a03d4905960137920e0c990520bb1c2072427a912b309a029c51c8a3d3356410ccd186c724161b0c057980b31c2072427a81cf225661340538a39147a66ac82199a30d8e1bbc51a920b01ea1b0c50d902b33be16e497295e72db25aa2c05c9eb2fa640b4117980b2ad647dc17688cf0ab2155c25b8467221e4082905ca1b225628f440e829f24cd66ae1f399ab2416060ac7bca35222e52ac85298f6a933677ca4c999d37016256c539894b78b5834be95499b33a5262c26c5eb016661342b08563225628f40e79bc52fa64334117960d2ad627ac2b0856329425cf2dc0c5b937ad6f16cef89eb0b726f5ccce810b0e2625ecbe25bd7946e19ecba0584d947228d43778a1b09ea5b34341868132ae4182913c45326b544ae8959735244e44ac07a984d37ae02bc0599bc5039e13d40e493e707ba06dc0c1904310025654dc0897b0e2668c4ced8f48b7034f64dc055958ac221d4aca512bb7ae02cc9139bc5039e44ac9139bd7378a613405981cf2d4a4394d55512ba7ce44acd55819733be4392cfdd37533f628e2b52d02b27b25a94cef85b912f667948f79a3cb09b27dc4f5912ab7af6f5cde29227146e0f74de88a370cca1bac05981cf2a4e5d042dc99df2fa64394816984d26816f5e0599227378a073c1ee9bd714361b74d5593bd21ca27dcdea5bd783926f141ee922701ea060c82193e7146e1c4405780b3014e073c27a9bd709ea58fadebc4bb379a6f44deb8a37379a6f3adebdbd70b72677c87293410cf664cc9da975f0d7a233c81282ed21326f2adebca3709761c44ba093b30d8e1af435c90253456496cde95bd5a9ca677ade9cf8b278d6f464fb89ef27796f3e7bd8f771efa27d47a45bcd90022014d555bcbaa1e28e2de4d3371471489e0e484f5014e489cde25bc789ea287cb1fc7fd2c7d63dea468a36a44f28d43778a39244e63dc82183dd0306429488b5bc5947e286cbaa5bc3947e286c40096b49e331e3478dc4492ff962ee51f8a1b24ce45d4363917124be1124c5d8182a70b677cc0285b908de4e12789cf1322463c6c78c563f914a2314b1f889eb78356847a45bbfaf1a28e2ddec8cf0976613adddc0ef2dc96ee625b8a370e2227d433c8fceb76f4084b4195dca8672ba498a52b19ade35eca118dad23c228ec6ab8a391ac24ac4b478d771baa375cbca9a07110e50ccddacdb534ae686a873c8cb36414ee69dc8faf25f147568ea90e727656ece459874b10022734d6c88ecb763429407a913ca39b27dc4f59950a5033f6c9ae91b92501520e14f9482a5274a4c51c54f9a9f21be42538ac72399584e51a84532c256e7e230864721b54c9e103839b264d66be51a99af373d6ebe400971314794e8625293a0b75b5de43c4877f24b228ea8a4c47100924522dd5c9f7277943f625d89f521f96ea625d88c50e2213cc2ac515babae456cb855ba78bae6e964bd894eb74707bc9d15ba182566172d24c97934916e7e51a85d72bc65562dced339205e553adcdc9f713de475adccd75b2e55) (ReplayFast.packedGroup 6 0x2c4059948b014e573c89584f503923f2c8119b53324627d4c56902f204a16bcdb85b53b36a3f2c811902f147a02c4059948b015e490c05395a9039a13d4da9993b26d213d40e695cf2b52029c05980b1015e66d47e5902336a664ec817948b24860ec4dbd9043211601cc8a9908d24de16e44bd8f4112165284258922ca6d34d949b485b9097a25ec7a0890b2942128c91659238946565435e84bb0e223fa4b0e84a32b2a1aec46686b52da6405c93f90a50312497cd0c8a38a02f6a7c8e294b5202e5e4a916d509119a48b2c9dca37205e28f4a4581b71e3a62b4c9d5b53946e66d47e59023205e28f405880b3291602bc92180a72b9e44ac0e681c913ee6d4c0db8f1d32465364d0c8a38b6a727c44fb9023205e02bc05381cd09ea4d949b485b9097a25ecc9b94a109463d049165923a1ca0ed47969923211a060c03f90a1a142422a78ec915122e528492d84b1216548b648a891724b63fa4d4f99a314713f2e51e95cf225607340e48ef91f9627dc4fa8a37245a48ac78e95d314713f2e05784f5016202cca4590311f966dc6389897b34625d5a7e5cfcb036616dc51b4fcb8b7240c451e80af2b9e44ac0e684f503923f2c2dc8ef9039a3c742db99649f97061c0c5925f0762429479690d726ca5f4c38898890b5e16d48168fcb20496a0ed2492fe9f9768ac22d9020aba7061c0c5925f2ba566d605880b329163d44c56897b33695f26be48a38b36b02c4059948b07be490c89599b5122e64dc7e58a3912ba49fcd4159b5a4b628e405395cf225613d40e4931f3346410c0c190a532da20e4aa5531f8d921b3498f5bbfaef26efaac6d5cf07be02bc05384f5039252847a19043094665b40c14f418da61b5498f8a389e8712c448b925b2a123fa44669a9f334628e2c9dc97b326e1c4cced862f34556a0e51c80b10166522c05384f50392573ccb68a3d07be060c8219a8333461584895856329423d44c56925b248625744bd978d327664dad41c6cd016202cc921998eb2773f2cc9d596d816602c4cb6924335061b34cc78a38b50728e42f595cf214a445c078912b12ba56a40539a831e5a28f405990cd01623d0cbe98f3f1e8265b492184f51ea256343898a3b25d20f7c0e499b52b9e429488b80f122562574ad480a735063cb451e80b3219a02c47a197d31e7e3d04cb6924309ea563451d92e90392663c50d919107e26dc4821993b349d66d651b84bb336a410cda9818727060b5417a8f291eb26d547a6902326a60a5c4bd83a514924c7c0dc86dd294d66d683e99a33276496c4a486dd1f9d6dc651d8a3d07be6d4c0c3938305aa0bd4c549b55052e3d34bd0593bb34664ec2b1856136e15636c3f8a38b2db6a0c0578f2d2fa63d0479f902d01623d0c51e80b3219a56a40e781cd09ea28fc50d996d305e563436486c30d8e66d494d895d147166d63778a3501e228fc50d934d24be429427a8a3b074628e4cda931f0f1a3c9416a935108e2544c287920b11fa55f2792ca3b0746429417693ad119e410c0bd920b1e4a417c2389b3325b2434aac6ca39147e286cac68a3f14361b5c2f885f32d515636cda878d347165b651f8a1b015e27accb69a49210e6e147e892ff0da6416c51c596db50613d489595a9014e02bc7968a3d016643340588f432fa640b47a0996d1476429451c895d20fa5632c95ca3512be111cdbb558d8e2625ecd1892bd33b64092792cf2504f609e40b08a392db25632cb6ca3f1436429417696011472257483e922924ce4d3440d905d32da64accab596d938a583c4ae8a1b379266d44a9996d12e611c4c8c94d52a26452c94386c30e1216a4d818a4b117e6d8a914ca1b0d021a0ccab897b33f96a0e7968a39143e23148fb8789147e02cc05897d3322e490c816881520ba6452dcbd95736814ebe51f8681275d56a62f595a9016602c4c17948b147e286c9908a38a24f28fc3419a88ab5344ac4bd99db0bd6573c648941918b2416464e941d09ea072405980b1014e02bc5e08bd52d5642e43898f5b282268c46309339297256bcad4991f283e449c36e8a1f0d9a286c5058a15372e37ac51f8e9f2422490c7389a830e2625ecced84b72452496cc568f5130ce28f2914c4b7346225ecced8559245212dc42a8f512f8228f2914d8ad204a1254cd18a38b5076a0c738921112f6676c72485eb244a38d42b0925b24524adcc569937194e3d442d990c31b564a2485e8d5930263704cd35a83aa2611bcd418d6f192238d44fa8f51194e36ac86190bd302635eca11968f23c2681ca179435353a426c6f18dc11b996a0ec56902535064f1ca5a8ab314716a0e51e83df14725e3494499a30f0e48d48219a82a24f02bc27a8713346202c4059897b33b617acde49127015e13d43899a31016225ec2f5902b0b66524496797d31e8664dc51d84711e82528495e935106de4c8451c5127a24e3d9c25b94050d8e5aa492195291fd269eaa02cf6f1ece6f2438980b1016625ecced85eb09ea1b8cd1c8fa3147e490c4a7895b280a15947c15127815e6f24ae784f50e2668c405880b312f6676c2f581c9224e17ac92193211471449e51f89eb224e62b4d15902524b6119ca8496a92296408445f86c7268e40b43af925f13925f4c48689031e5a47143099b14b0cf200cc334fe98ace22fc2ac5a7b8dce6a7cd3d55298eb2409492d94992bc9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x66f4a794fcf943628fa9c6cf91271966f605799bd014e59c492d8fcf325645d4dcd984d09ea072450d996f1472583c92693ed0d9217c42f999a32296410cddc972924be667c1e653ed89ea61348ba9b9b1f9e64ac05780a7337a59c492d9aa314766ef450d996f1472583c92694ab146a02c405981cf0392484c9f6996b368a5dac0cd908903126dec80f90a5208640b4c4d920b28f5667e0cd8186a8f751ec29b524d943612ecc2788cd0e223fa478596b5269a1b8ca4c89c50dce6a7c9269b0ab25766f47e79175373659c427a9aa3147602cc05880af143664ac388925b29563c2cd159bbd146a484c238995b1472407ca0999f0b753496cdd45aa3ace202bcd51592b87e65daaddcca1b2e89446625d88c5221166f648a875922ea6e6c4bd85b7121d5e4e812954509661a9a7e7d1752a09613689584f52ce21b44363984d147a029c05786771f9e4354c3e9b190e9245d433d8805147e66a47eb84bb0dba5e4c4ae8a38af275e4c4768923124e3fe4b1688cd30c93f3e27a96710da228f405780a70d8e3f3c27a91752ce228f405780a70d8e588492d9bd3204a128ccd18a389f9f5e5cde7987ca6b74294075935ab767145c2869238b6334f1c7bf9512b0fb496cd158f7f278d588651e875110e260f492f9bd11fd5439e25d8a3d21ce5884465846930fa21c486a886ab09b19ec8ba9504b12b16bc48b8906ace359c451b9895309a45d4b388a3709761c44d8c84f5225659c451b84bb0e2202bc7f49bb31f9e1b74de499bcb63328f4dcd8fcf0cf6615ac26c5af309a59c451b84bb0e2227d42d793b30d723f548138f6b1f9e1b1c36e9b1922326ee48ba912b09ea0724de4992b333e28f4cde80af1fd1667e51f987307be03ac0c459bd946e16bc9d986b30d6e5b4cd845bb3ace227d451b5879a4be6f42c4acfc9146d613651b8917377227d4c269020b4ff16b4d3f59cdb39a625451e9879368a5e82d29d77904ea694a785ca1b0dae17c42f98f0ab4c328fc1f991d6ace328e4b3891ab016666ac8ba995b3566286ccc75ab3b56628faa5dc107297559c651c912b22ea073c05980b1235625747ba96d9335659c4d30810d1436530cdd9902d22e227ac9a499bd229559c638996d9335617ac4ae8f7d1ef23dd448b897b0b5a18f47e9967111d223ac51e8741333e17ac50d917121ba6e34b54599f947e0a7c8765251a05a27ac8b8939b312a28f4da297a1268f08b4d5259bd8b221694c9c5bb3b7666d9451e5a619ef23dd451f90ed07e643949e094a124be6982844c0eb21114c6622497c8a337466c51a596da86e28d2d8eda310c6618bca509936b733408490a9b989f971d1c81258bb8b325252958d2251c9238d46e092b0ab9f18cc3179936b24718cca895175a2ea648c51f8a1b14722574ae786d712f6254aae7d5cf147222bcc5d9923147e583c8ba8a1b014e13d40e4934d138a63a4821920b3792472ccfe89731f9545d6ae780a7324613d40e49175363a65b498c8a38a9bb5374d255319947e286cde4895d2c1e22bc3c3878d22e24d34b5489c531d217c482193191f97646452586e7334545d6c918a3f143660bc49e89eb14721e1c3c69171269a499cb54881b2c15573e51c9923147e286cae7925f269a1a0c340995722ea639c8a555cfb24628fc50d95cf0dae17c42f996a8ab9f0724ae78a393176060c821895d1f96648c51f8a1b014e073c27a99bd12a64cdc4f59bc912e664649a693470d8e1a048a58449228562ee895895d324628fc852912d32d966f61b599bc9f9728e405384f50392573cc918a3f14363f2cbaa996d13d61e1c3c698bb22e25aa440d992f26993f2ec918a3f143660bccc78a38b63b28fc50d8801139a6c72c91d5cf0392648c77d8f031f960f7c7a892512b9e3f2c7a883df0392648c7818efb333e1bbc7e581c9039e44acae795a93246644c05880b3291602bc05381cd09ea6cfcaca89152b1a528438b8709202e52d2ccfd96d0312667c9158a370e2212ec2db93b2a4a328d40789253031228dcccf8711097616dc9d95017915a405a7e5c1c9039e44acae795a93246644c05880b3291602bc92180a7039a13d451e9b3f1f964944aca94a11e3a52d40de88ad245e072427a81cf2256573cad480a7016202cca459923147a07340579243367e3f2c92890332b2a2454ce984471e3a06f477f8f2d1e625f4c937902d1e7948be0c483b1245e1c44b0e86b5119a405a79ed8891e795656c898f031df640cc93f90a52b2a49fc2ca903324be0ec4d1f88ed245e674c3a19889318956560c4999f2456565451b902513ea62b2928cf031dfe28d492880f1291267ec82184a314725c24a5099b2b227644c4af92509f971b2437786cd24a2644c4bd894eb67f68c436986c30e226cfc51b922f01e206c41d88188b247648c38984f5015e68c2c91d5cf014e648c51b8fcb206a3c04cda8a3d36e216e493781b72b2a16b48125b71814e02bccda8a3d1f9640d405880b329166dc481284a30962496c27a93651472668c36186f30d9a3fa4de49aaca6cb25ecc9b5bd38ac63dd436886c737a668aaacac4a32b2949be05780b1039a49bc9b2908d076201fc8509b7ab6e3245c4bd9936b2473f2c81a99b5147a573c05380af016602c4a45912b09ea07244fa992336e213d4057871134616dc681285af36e13f2ecda8a3d015e) (ReplayFast.packedGroup 6 0x692c5e090b92d562f54a08904b29725dbc9088c912a0a26d4a6e90c3217a604c6e088131bd620046d696d113d64ce49128e49239e1b0c3779a83146a35bc9298a391af66bbca11968f23c2681ca168dcd286a378ca1d909b2e9e3954734940923f642fc98e94071cca394471e96ed1bbe37246da9a1b1aee355c6b051cfa2625412d25ca3b20b628e2958ce9d2562421c3159a82a56328e46ab9811256202bc0539a4b2db2473a958d0c3217a4ac2a5dd41322ea5414c9599bd146e073c27a94bb24525234b9c9130a45359c40579bd3282645d47859505337a28dc9149b851476029c27a98df297627ac4e1996f379202c4c9581cf03925f4c81695971f6e1b4c82e952932313edea829b85147627ac4e19bc91f6e1b0c3778a3532321d8c3ac956b204a68ac1169509257a11c4b73936726a262649e14fb7a2625412c8cc9eb1fd6646448a94a11f6e3d0ac8cc90d12e66464c915b8593d6232cdc2876123e552ee8ba9413245266f451b950531be64ac0e786d70d061a044d494bb2fa627ac8169869205a28e44ae9957311e18cc4a95229a82645d4a8298df325666f451b81cf24ce52ecbe9902d245228e2a5dd4bb31ee28e2cb7d41322ea5414059992b337a28dc0e790cd297663dc51c4f0bb1c245d4a829412b6ff6dfc51f58dfa82645d450d9504b7a7504c8ba9505015e13d4de986d134616f4e0578a1b13d613d48959175337a28dca0980a737a62f0485c96ab17aa504482594b92872327cb6a9415283a329ca6e98df323e507c7858a1b282627accb784f522ea66f451b80a7205e02c4059992b03926d14bee90432e2e6d14bee904313d6286c8178f77015e029ca09992b337a28dcb389175039e13d40e4881b1032417451c9b0320b658c436194e514764fa4d1597d32426116c9285717ae2e5ca492f98e927d20f34dbd90a52f42065c51c8a1b3606445c36494c320b6694c1169aa514753c2e74e8f0b3512499cdc98deb2da2324490890c3217a604c51c905b25616d16c95941309ea45d405380af37a6286cc7089eb32de40bc7bb80af014e66f451b967122ea073c27a81c9368a512436186ef29ca4bfcd158a352fa628ec22d925304d24942a24d6010ac640bca24844f1471512629c944920864fa49c08f4b2f416f4e7bb9bd32fd2495c14f9506a82728f4a0984f5014e02bc2b19aa30d8668c2d51d3c71f161c4ca8957dd9eee59c427a80a7015e634436185632fba68aaa09ca3d2ce243848959175282628f47bd9aa324be3f5c4e6880537563d22d51ca3d122a686451c5413a04a613c51c592bace245d427a80af325613d40578713346217accde8a372ce245d40e79bcf34c2286ca099175337a28dc27a9671015e6f3cd309aa3225613d40579035337a28dc8ba9671379e6984c708a1b016617ac0e781c924263ffcbe990cd205a093c51c895d23b65ae4cf898e114361c4c7b3881b096e1a0cd1c91cf29fa527451a91af24a6233c9a997a0b3e35b648739171239e28d492999f115fe4144ce659f1815e45d4cde8a3709ea59c4de79a6114365274af59266b54728ec8ed8a38a8274bfcd159025147611c495e921328265b940859a1d214a6a8aa09d7d3282667c451c592bb25662b44fb89eb277a28fc8eb987d277564ae3899a3134564094c95871308ce25ec2f58a3912ba54144f597c724c23db47b886812c1661a2be3ca1b2296254c3c397c732ad64ae51e90e1309e28e2c3ed25f055a60f2c27ca3d09461d2c4599a9524f620147eb58338dd660cabe3d1712bc96a8e88b8a389fff69842f596e502165ce4d0e8fff214a44c451a89a51336257c9ad844734721cf43a8997b11d1439ebe9902d1472655cc7390209fff5b940859a1d214a3ffc51a5bc7a0066d5ade7c713346228dc51e92eb302e4384d738a38b0835284d2f5b9bb43a03acadc584d9026205ca83579daf3a28dacded9bd147a6134b3891752256073c27a81c9016602c405380af31121c4425d9b9b308227d4de79bc713ea02bc38899bd147a6224b3884f521ce6a8c2da97c6b79f28ecde7925b309e2334c3e97e913ea12ec388988924be3f5c4e693bd21ca64ac8159a1d270e28d4b9c9a2136324384b969020b0fb61f4d4f8a3d379e496cdde9ba92fd21c448159a9b0b6a57bcacb90e5036e0bb4b00932f231a3e2c29b9043216664e2d4fcfe920421d7c3a1886721c221cc7c593c70dce6a7cb6950b3a14a062ac3ec4bb24b6613c46687111fd23e1c22d987d1f12409436686e70de642cc35d8a4b12e625544a954e5ae725392b69d6d311d96f3ede78a3cb78f13d40e791752ce26134cde80b3015e6e6c3888a3d311202c4de39bc330821c4451e98892c7628f4c44983d2c423f5c4e68a3f21ca40acd0b563ba4b66ef4b1d925f1fae2734c0b9bd1147e4ef4ba0992b21ca4e1cd0e85eb0c265ce4927563bac6658ec51e902b346251c2b1dd0e52b2e0bb4b00963ab78728ec8739aa3205660f4de190e51fad51c623390e128e24082c20c71109763fa451e98893642544cd159841119a60f4438962124be3f5c4e689d537666f4451f93bd325643949c3905d2da65ce49ad5b9b815e45d4cde8a3d100a200451f99a90e2259c427a9b9b309a66f451e917525d6583cb6c8a38ac1f6a6c86a5b9bb15a610c92d9498b25716e40d19740a44f489c51a59bdb09a)) (q (ReplayFast.packedGroup 6 0x5f328c7db6b14766c8c6238c450dde1be4da29899282242e45e08a390a4a0c1405797db33c249648f29601147a463c0eb96af33020524d5a8a372db25d2c51f925f324612ecdac96daa9a72f5485794113132412c090983717816d160909614b247203cb0c5b6bb646311c3779b6b3646311c62285fb18da67d437796ab0242648c5e090b92822412cb0a8bd4b6d76264a0890af21722f545e0851d0a126daca608a36b247311c3778c450a3a14240909acf36d628dad91d0bb364642e45e09923147e6d1451a90af17aa026c29485090a3a14b4bed94d30dd660dccc08127146e440cd5a80d101aa4f74db58a3b355e4c0c51e57fdaffa28e2a69d7db21766c8c85c8bc10a5a1474284852932466d1451a94d30d8e56ac9e194f2ab571b34cc78a38a9a728fc8578bd521722f0404d9837243666040938c59146e440cd5a8c6101a203549ee99f518d60514c1f8a3d26066dac51d5303ab2e41d497b5b458dde59fcc4c5923b64642bc5ea90b91782026cc919b45100228f49819b23215e2f5485c8bc129a6142428e9b6b298228da981d71314756dae237871928e9534eda28801147a206c40c881d32466c8c85c8bc1215e2f54a69871300d21bbc51a82f70136142428e97db05d26dac0668a3b018a11bc01d8a3928ea6edc51b902b27ae51e498154d39436206440d94d3100228f440e95ab242665caad5ca1b1032206c51d89832b5628e2da2d923364642bc5ea90b91782026c85d9b45218e28d4c308c5918c267d49f28c6d18d628d48578bd521722f0404d85090a3a14b429297db0dd61c4cbee82f700d2441cb8b809b060a09b48f25717947647f4258930101ae06cc062814d0315441e3898a370cf612ec883861328ea5c5c2af51fd88de47f2b8bca3b119e09b41735afd93de6bf2beed06f147163deba19232b0c342bc5ea90b91782082cc3050c78dde6094c4c5b4594726d14c919b23215e2f5485c8bc1013614b429290bb2fb6431c50d809b29ee14b4292931f130628ec182921323ca41ba863d3c503ae62640688a35370e4c4c837530381365beada2db45260628ec2379b2321722f048578bd5013628d486393e50e26142428e88cb0abe12ec9e18a36a6076c8c85c8bc1215e2f5404d90c704ea28e477b8ef1324614b42928305260641ba863ca39218e1b243669320a18f40b451c8ef71de2648cd9190af17aa42e45e0809b0a5a1494bed90c731ee5bec83758f794725de41348a3b130625744a650c78bde428c86398f6b68b6c8c8578bd521722f0485d97db0dde626404d93c4b1ef586451b59239432648a9e1db23215e2f549e198871469648e40988c5364642e45e085090a5a227c3c48a389e8704b40e954d78e32535a9e1db2321722f048578bd521761bbc04c96173133316499591cea6cf56bcd0651a192ba1d048d052658f0e5caa8a6d14d24c969360f29a4cadcf5804aa1591983fe51627e5c38b0726292279bca3501e23cdc0c458fdb1fa3f547e588ecaa533be478097a09f6f45c4d354f5b9eb6430acb7d59732d55be651c84530dde50dcb7c9956b70b1b9c3798a4aae7317aca46c97b12a548a615982b103054bbe2dc92ef0c69501e2f58a1f30ed67fecff954ea99f533c6ea54bf866252fadbec3df36fa28f2a12c3dd06324ef2a11d423284a5e1c6bd5aafab2e6abad3bc9f534ee5e4ab47d88930355a463b09690a80742e4a015475897647f6465855eb4bb697451c501d8fbe1f7480e91fd28e96a0e50f9bcea8671d1c48a903aafe75fcc3f0844f28656aae50f9aaaa39f3184cfa50bd860a698c51d54dd92f6254ad25ca3f053e49aadb9cf691eda3dc43409b72a5630ca4b9e573fb6b60aa4b9f51898e1a4622a5dc2dd03a55dbe40e881336b56c7e1f39b1ea23b292448c911c9f5f3ebc7dc91ba9e170c64af558df9436663a971c12d015e4b8cc438a36b7a707ec1038a48a6df19ec0ec59cd82f2192c51a4f3983ce075a7ffca3f14365312873ca3d0ffa4812bffca3908a65ffa8eac71909764752c35d86b02c1530e6598cc6a35325948d45bcf8f126d027efca3b1ada4bec7ef52d78e324b5ab38c9cd2b356e364bd890ab0534294c149b74adcb3e743205bbf84da6efab6fd6192041456ec71915ab38b286cce254b9992248449f95413894e14ea9abca0d26ad64ae92d9832a75b497cce193acb0bf25ecc2f5b0ba9426c2a8abc95f22ad67f63c499fca2eb2734d0c5a15a14a23a2b61d4a12d8668528f3d4a1204a1d1cca9507b89364852c26c7fd309a28f27fbc7591fee660c83d5ac7b58e479acded9bd146e45d40e781cd3256504ca5c8a3f21d60fccb6f93bd02fa5b9415497d2a97366f451b941322ea286ca5c86d70be217cc8a589eb371952e6a09992b297228ec1d180b1016602bc50d99bd146e0434b389175039e073427a81c924261c4cc709bcf298602bc27a912b22ea59c4cde9413379e1c4cc958a37039e1b1c341868121ce5b947ff95c31e72493aa61d84b146a494ca6189eb339a01140b381609e73187cd154f379e6e3ce49b75b8da6926e344e154b9a3b628e2a09d413225664accde8ca7146e59c48ba8e3509ea072405380af17822f5485c96ab282250e482594152972327ca0e96d537a6637c7858c912ede4844a82991f13d6507ca5d880110262064b688deb2562541440c881b20ba) (q (ReplayFast.packedGroup 6 0x505682c9414a87350e464e584fa872327a83cd43928295a5eb4b9078a1875a5c86153f9ad2e326a85cd0b927f1504685c9410a15f42bc9fc596d9ed23dc47b6897b250963b617b98ecb08325bcc2055d3a622574acfeca1f33f95c663559718a60719b4981584b8bb6612a8c7d18f147d4f66bbd93d8ae675cccc385063a0c628f2a71d86f29c568ced6f9a32a46b3dc491a57ed943a5fb2cb9c78932e567a6cf48a3ca43709b490d52ef82124bbac14c59730516006c008a3eaa533bfca945425a84a28fa888d11114714eb64e693acb77b0c14dde574d93ba5d32cefc32733bd6eae4f59baab75f204cdd756fd86325bf2c4dc67d313549de93b8a38a72f3dcc9cb570fae1e28fa8d0d1a1147152ee23892dd01a6155ad20c80f3481560696e84bd01a21572de4ca15379144be3c3912eb11f3dacc4757df9eda5f7aa5bd4b7146d57763c095dca94b2314bad889ea00f15a4be658418b3a52843a589e111dd52f63c288112e555a563be9694b3cf22cc51a91ab08a6679aa90c81b2a414d9ea0e93669e8707ac7a1591db41a64729b3d36732394d6e2eb896514321e244a4506793064a2a9eac79727a94e1e8579410b4bf5b84a6653d588d24f52a61ca37194e4844a615255897627d4c6b570f94365c3a9ffc1e503a54c1e9f79306afff28d451c8fb323565ffc81256ef900227343a59790b10b22ccc42571b8b665c6a880d1010b6618f47c797c4ae4b01a41ef9724a60f4c1cb7758c19ef23dccc605823b0466e72cb9d7790efe65cc51d5689ad1228e2b78d6f127fe399a969c98725a551a6a34931ca34f0484d6799bd31f54b361fb92ccb5db28fc8659506b3d32784cf451458e9628e2a69d4d3147d4e2625d88c510c544a651b9b450b5612ec9d956178132585a7d2cfa522514e9623387132a254e369c693a4b41328e42278f930a5d3ece2298fb2a9e365ac8da4fdb9fa63f6c93f53e5aa3a6b52cc2c93112820dd41bc836d330a28e43a5826d14760de41ba8277126224e44a18941143628545058a3f2a0a4f9492f89d51fae4f0487282ad29e240acd0493890fb64514d768a0b27ca27541368a3b147228544a0893912620dd450d8a3f04ee497c9e08fd7055a53c4872902b271245143ed9a0913ee0de44a187a910626b7c8d384ad097243cc51b9817320e49547e89a5ea34f40848d38a1b147e641c92a85b90f864e1c83386cb26b5469e51b87050966469ca5e87bf308152f649889391286250483392830d964d6ca5e5aedb5da408480386e7294a476451b958134396616cc28fd729760794cb655818b72641ac20c7c310d94e26d0489f714721d2c51d9391271220c48109adf095a12e451b981730824952d04ca3b14721f84d0453e594721d2c498894136ae28e41368a3b0fc209dc50d8a3f06ea54143a58379126224e44a1894129e24f9436786d92b0253c451c87db0fc254143a5984f13ee28fc7bc951d2b96439407793870b72641c8438a372e765e5c2369282b09f43cc870984eab034eec9e090e5055a0f74815951d21e64384d6a958135a61ea481090670f7e6a829f2c277143628fc5058a1514721d2c1368a3b06f20dd449893e52a3a572c1ee90e5278203bc9c389f70b72641c51b9aff203a21ccc7753e5947209b451d87e1143628fc1ba950521e643849f28a3904da28ec879827704ea0dd450d9505147e1f84870894129e2282c50a874b06f224c449c8943214a404c8528a1b147e282c50a826d147628e41bc8375127225044fb9325320e16e47df8761270e51e481499d520414c9651b901d09665e02809d3bb2782439415682ab07ba40ac9c3958135a66b5447685b935be1ea48099145264a52f4a5192c7146d4c9681093250e0e696a9f2d54b07ba6f349e0958113ee6b7acc2ca390e9650dcbe48a3508ae64d4cc25861a1aa5e42863c81d147d679e37584a733cd4f0e1ef93f586520f32d34da1b34d25e1c9fa55ab86120e84966516f92f645ba981c5e531e16abe8fd90beb3836704cab56db946e1c642d892e4a5af231496b5a418cfe6902dacca3912de5582c91c9cf35815cce2ca973330ab1d048105aff946e4074d7f9144a7470f940fb82f527454f669ec901eb0971a04389984aa31f27bc8ae9348ac5f58bc29b57bfaef209b4b5e58c7b18e2b44bdf5b77946a3dac7b3896f08966dda9f5c0a927d5607e18280af053e0bbada2c6b9036e28da92cc26d24b15c7e50c971eacd728d44af906aab170ab44009340aefb0cd41999330a9a70ca4d30526da846355cc08521baef26d0451c5a038e26285c4f8898534056afe2a785510c6963de51e98f7357d6c8ed918c470dde486cc4c9411215e42e45ea8bc124da6c8c623921b3132504485c8bc10a4a534c377977d188a18042fe85f52b1659ac96d812d368a2864c0f558bb646311c90d9899282242e45e0852d215e2f54a6986ef0df231142ff97db147e506c0a4983f20ea28f2936d4c1146d607ec0f926cb68b2864da2521ba9a66c8c6238c450bf631b4cfa86ef2d56048490d94112b166c8c6228c470dde0484d67558b946e12ecac58bd528de412c28e8bc0b68b2524b829802b6d70a3cc7c54d3b646311c62285fb18da67d437796ab29a66dac51d9b23188e1bbc62297db015e6d14c4c941121722f048c78269301e6154bbd80d10196052c02f93dd05b2) (ReplayFast.packedGroup 6 0x67443a0985525fd541e8878a3912ba50ccc3f94d70efe25e43b086312a0e232c9c699c725e24bfaa83c29f2a0d671e7bc85ad338d416e82d8f6f20b9443e26c9a58b25764ac51d910f147a13648e5972b344228e4318895d28666f24b018333066a3dfc9bf99ab24b564ae51f8671139e27accd25603b79228e414f826d09b218c4b01992b2aa24bdc95e9b1ca21f28e44ae91cb0cda655c887537f8dd6668c346992b92ba50ccb05925b0dd664ac9bf9b67334653ac45c88af30e21a147c793b0a39728f4b958a3b3442472ab91c8cf32d5472e26c9a5994722574a19829f0c621baccde96b32dce6bdcd2c91a729ad696651b89f52a566962b95d72b239628e418f895d2e4619b4cab910eae475c8c51d572b947e19c44e789eb3349443e36e86d71291472e51e91cb2e4628eadc9ca1b3725472e3389998ac5b3decc9551ef943613647b791eeb3e71364cf999bd2c5a28fc50d91cb23df4174371562d84da1364a8196b322726bdcbff4ffd853e28dc4fa86eb09b25acccde96e723ca6bdc4679bbd379252a425d8759294e2194b2186af1ffa4e44b1589612c595c8e3189723147a688451c86eb053e47bcad084d9239a5acccde96e729da6bdc88751ef947228f414f91cd23dd5c8e51f8a1b23964174c78510fa04a1d6488751ef8c5e5b6431991ef2041688651e8a3934421994338866d146e5c8cccb8a391152139c50f94d72e9a5caccfe897712e65204994937eae47287cb919914ae571e14408972aae473e1cb915a21947222a42738631143e589c3c4936b1f0e5292b05cf751ef253aabe1cca72f8628da930c76112f224347e89086a7634ec48e257c7840666f40ee56278cda17c49b5550384da540acafca3d11665d0ccaf9626a0b7286c82d587d915e1f7498a51d789ce475ad9aca3d10026cd28ebca1d29394e763a5939cb0ab245c81d4f7fa9ce505a9bfc95d28661bacd7b853330663bd49bf8f7f204a40ecad09854ab9b22a4906c78929496a6651f83db3531553eaa796ecb6576cac99c554faa9e377a80adac92d194d8e6b09362af875f0c80a56e5af866a4ad95c65b299d3e367c69b2ab717549cc0d5901ab424092a32ce3d28ca6402a6bca350b3a445aad8ca0b2f794cce9998a3ea6c75cec9b154139f1a3e2ca095af79f1a6bda9c9d7592e456cae7c58538a24366f46675273a4e628fa7dcd4a111dd588e3bd9622a93b204ca4e4fbda03a4f2ad03c80113854f2e62c8bd517825aaca0093cab38f0ca4ce35a35946e329c9089a34ad1b5a34d035015995e59669089924aab71144aad56e98ffa47aaac8c3ef07d22922874d0e92b21611e51a896f308e578cb749024abfb6e7c7a456f780d25bdad9adb3514795ff6cab97fc9fb317c44a44ef58dd63bd2828ca3512ca62d2a09c6eb2825639e51c870f141628544bd85b713ea698cc73925520a23f6423895fd1216596481290151f7a1ad47dc89030ec6242cddf8911238a22fc26c92bd2dea4484d9593929fb3285450592550b6e17ac387897b0c823f8c7ec89f509b257f4485900b204a4054ad894d6a0a328e450f8a1b147e66f482896e711666e2a828d9bd08c2285450f98e724aa16dc2f5870f12f619047f189f5121640548288a0b2dca6efc90656e58caa292c7cc85eb0e1e25ec2db96e51eea22fcae656e59f225b92828c70f060a6ef45639a30b5d311c4d7458e7b4f228e433c86772f2e655cc735723a0425d6c3af9722a46b3db491a534b92ee27c49a55487a90e28f28b3c5d322cd46168c295b4a35f580417355df9196577aa4ec8a92d2953f66b192c4a4934b7438881d09edf3dbc7b89248a7eb0fa41e993f4b4731c44c3d59f1afa2221cd2b5251ad56430ac91d25f3245588e3a09622a4bb136492e506f916641ba9e5cbd527964942bc4ce5d1256397ac4fd89f1471634ec699788b40328fc40c96b4ad5b5ab4bc39a00b4d769ac0968a34ad730284b7d5aa387724bda92bd0b93132311a965d32b357a4b2aca6c1b13299407662c901ca893456c9655363b572681cbc3d7871aed6516ca2951d21c1417e82f8a9926c5567ecab959e9e2f28d40f28f16b51304b40f281dcb42728f44079a12b54b1364c495b1784da0e74d8b5a53a60e5f42dbdc49b228563a68889020ae5304fcb275251af86596c9fc53e9863e0deac48ca3512de489a829ca3d20a648e2999ca1b26654ede22b8a389f573eac7da93b6a17342e4cfa9a053122500aa72c0af04160742b8bd2cb352d441e4fb83f31219661e3a39986afbb6a4cc92954d34b74844809548785ee521a963cbd52d565002a74d7790f120bb2915c8a1113d4d560909aceb41f12c4d07558f92de563ab98c9cd10025cc2d74c04f0c695eb643997ad35d140067fe900126a94d7e9af8a34b1f363e414b922ab1f363e4a7454a3b09e5b529d4d3a9110621fc81256138df2584acead40325954c963a588a327214df6da2937ca027329496552f9946e1c3c97c58ef946e329c9088caf362142be85799f5340a6244d5e501da70e3184d029899188e6af2d7fca3d35431d2c4f0995f33f14d9ea0c9366b23b41e4c27941d2daa6472d8ec6313639412e9c3904ab40f364cd03557b9b2655ead00cd933401508e6c8957ab027604ca11573bb02635f2c08d8112845647e662991eaa9b3314aa65059a0b23272ae5d059193d)))) (q (q (ReplayFast.packedGroup 6 0x204c50c9b7ea32f66447389196b0f72314c3d56f1ade24c22dbcc95f36f15d662eb9a4eb3eb39c4a0450fd902243f2825cdd52f2a6ed2b76d2c92dda412a7f2d29531a54c66cc89225263140468088fe4ad2f4c748ee9696a63350ec8cb5697b48e5a5aa1ed4432879577e3b095deb1f368146da98f8a097681485f5673a15e59cc8255bb5a6c63584a188d77286a50ec98e90bf340a50247349991213655dca0e8dd71b92221cdda5553a85a55dca1a9552a32f4c74b4bce692d2e42faae3c8cb2b8e465a9d0d43f325d3db6a218f6cad2f5024d0258f99b9250248ee8e691c7a45f2a1ed0b71cd250f2c97d4431cd23db685f943da8125032855d0ab28793f7e8558e56ae9f5d3ca1e517dae9e395a856cdcf1bc950c66e69430a83b37346f25079a0f25072a0ad41528395066a0c941ca8873a74a21540f9d3a503aa06ce9d28194c7674f9442addb3a7ca075a059d3e503299fd043267d4c26984905921763184a019a0519324bf4d069961357237346f1909b2e9e395465799251ac235dcd0d8db51b92377cb768e3d1ca239ac964931d282a5074a10981123c250b4a1a943f23f642b48be8ec8b32b66547ef54d3a9a628f27b8cf711eda64baae6c4db2b995eb643797acad733bccb5c587db0fa28e2bf9d7f314716a86d508a3ca827504c51e571d8bae5c72b7bd6f7147941be8378a3cb6d76dacc7c53038e264c0ab94c2732e514fe69fc9696a7470e149d15bbb863a6eeacefc12733bd4fe685c93f8a35346a451a55f9b14a57e49d052e792f259ea862d3dd00be431283fc8ff12023faaa3ac71109b251d29a5c8c9142a1c549a556b3ad66520483f8a3725ce622451c895d32ae4c64b47507fad6641fccfa9759290228dacfad07f2ef26e4c51e829f2ca95d669739759300541feb598a3d290241fa825d04b33e96c164bd85eb129d41fe053907f37266c1451b866509761c44a53929f053e0bdca0b903729be6c8294fdbc9147625e4465985312b64a7aa6fc09b37260a7c17b8a3725ce1994a0b97ab143e6efc51c94df12ee6454a5e974d0be65d1c82e975b2af222f49155157aa3a58d294bd1e1285d52ee28f94baad6741fc51a85e12d66645451c56b3ad6641fc94b8a3522ae2854aaf8a38a2af455c4bb8a392abf28d44af9b930bc21ba42ce955f2e6a27849af988b225e6ddc3a598412b1e653c43a84a5201e244c3498fe3254a54bccf49713014a5e02b59db93147a5acc94bca3520fe28ec2f08979252e643451d5b2ba6721964d95507fb01a41faa69c875094a6b5ccf488052dcd41fe51b866529e55e2697599feb64313ccd90547588c6158ca3a5799aa8a5e62bcfd79f2f1241fca6952fb9aae28e451d8d6d25f66aeaa24d44933155d36506974cab031584ac0578793ee6542c61c66f32ad638eaeb98e33185645650f9914ac5b13647bc962ca847508cbc3957aa1935e7cbc48a4a9fa317ac4c18946a1a328ec868890d12063f4486450e399766d1465c4f039e063c04c6952eb9ee63dd4c4f4f8b9ef63df4c4f4efb9df23becc695b93947e19c4dc95451a8a2086a992d3251471630ec61970aa58b355cd2292c52af55d36453974c9f233e447c5935ca9a7397472f979f2c9a24acafc5553a1363a7caa95953aef24cb2bc0d0970142505aabcca3713ea12e4abc9780a7431afc9d05aa19146439a80cc3eb0799504e24e88032d916c1626c9b04a34f4394b7e5b05b60a64acb9a91a70cca19b43378a37147222cc897981b2826417481390190e962784d50995329a623c4944501991660fcc25383193332654480c92eb21b246ac87151a7b60a18c451c91a7146e53844fa952b20926c144599413204a64acbfc831921c2589c2539bd72a1a666c92f958aa093412451d5627b60a18c4b138a1f26d619bcb65536b8c6218a49b55b0589b2469c3188a370cca27d4a9594e1147a0a7c37599bd14726c1433286312c4e287c9b588a91f0e4832d82db05282e5b9cdeb9af72a424092d82ca39146e199431889f52a56538451d89790efe559aa90c95d28656f5e1ed992b14721bac51b86650c6266f44fa952b29c20a7ca0b96e735ee4094d6086eb146e199431889f514366f5ca9086e30b6a6c147c3905d2296591a8d3ca39234e535ac95c4d9325628e445994130c62679c51b866529c227d4a9590250e8a6224ad89bc9353612eccab9b8b294e545cca459e7b3ce5204375992b147222cca0994f5265e6e2ca5a85430a7e5684bfc902521c21d644359865100a4732cf3ca39146a2594bef992b11666e2ccf38f892ccd68869dc9024b1b76a4cb2c510f91525b9ac73d8e7331d69a6d348db4b25764ac8878a3909be18c4a6b897931b628e48d394d6b1b728dc97898daa21f64ac8878a3b325619bc51e8631344228dc4fa84b92a56529cb4297591476137c24c86eb060a65747c695450eb225ecd855685946e27d431884b92d0a16e4bac84df0cde40a451c86eb29ae0484d2c96b333be3bd4acb85431ffa42d449d89370dc5443e51f89cf13d6206c8f45a219472469ca6b592bb25628fc33889cf13d66692a70ca3713ea5382c95ca3d325628e4d10910f2c0654ca887ca39325628f4d10910f14720a7cc3f86310dd667cc18f83db23de4d02887d10f20b6541ab01ca3912ba61fc338999728660a7c318826d2c0611a41998335329e) (q (ReplayFast.packedGroup 6 0xef44fb8a392db21c644d9915d24364684cb59139119e1374b375051a4ca5382bf6ca35147225bc229913d0b32238446f97ed0bae414405790b7103a0a7ca34dae7147942de51c911b2dce53fa8e0d7db0dde506abf6ca352fda28e4454896f08a6506cbed913d11c24702a72c2a905565b84a724f0b92ca4b9ac2dd3b730b5420e51b9211194e32445e08bd532ce430c841915ab00b0f74c028f0aa2b73244d0d9a451e063e2c8ad54b39df652ccbc5515983020762c4dc5dd313568de82392df3482126c51b9a37228547c64b285d725cd4d26341881b2691568e5e095a2b14f0654c155afdb5fa28daad1d6ab27f15a3e18f9340b2ab28dc89799552d1d5aee13691e4a1635b6c51b515ba2b668d29fccc91188a42e464c8a3527f242c4b5d561590365862cbbd9772c295aeec9296bb19225f74c9295a331c560161df9805314e0aacbe991f0af133becbc458f393d663cc9d7868322b16556bcb9a9aa78f4f1ccaa979aa2b323144099158a3f72f04a088c9133ce50e4a61942121723264c77926d23c235bccb08ca7195e500cc92968d1ac250c46bb9435287655dc84d99911cd26dec6da8dc923ba38f47288e65259247ec85b946928c65174cc58fe4b6f73244d0d9a451e065c2cd1a5a539aae28e46b78a3b1baa375cbca82cd110e694a907da1b348a3c0c7c5915b241d438e6ab8a391ade28ec64894631baa375cbca82cd110e5c2cd2b90e327ed3bfe17a98fea22328e43c391109e0322cc51a896508a63c0477f8ef907ce5e84a9897db36f64b7aa98cf011dfe3be41f395312f424294bbb5893840644bc4598a3508a640ac099928d03b2624c8da97db0ac6450c7a4849b2c2149de6b7954d2bb249da94fd40f31aa4a7a7f2d7d11fca59b2d72ca3713ea1124227968f0b6a6b92d2dcc9134b556c67d690fab4b76a4cd2d5977b2ee6782cf3d43920f14cde45984a30ac24cdaa6bc801231d591e1f3960d2c8d5c5e80a97173571591ec7a977aa07b6ec41f3970d06f60e04c5496cd3056410c81e97e0b5f309b4b7a51b588a646d4d7c81d89f87410cc7556f5815e0c148f2518b88a627ac2eb9627208241448ec91a92646192425888692316220cb7a51ff87ce47fa830c4b1237547fe8ff8fe12dae018c98981912d9940f681e96f5adea450a898ca350dde445c89890611f861a0ccab536d946e66f426c867b32b20b8ac74ca392db2655cc74519984da259422983dd3776469c09f80b32c9e175c8ff919923b24144dd8904309464db29dcc61527715cfe09e813f2e7d6a96667912135496556bed9954a0e71c7c839552192f6175c45998932bc64c8c55b92a90c76496c2d9979b35ef126c8805aa584da25ec2eb84d90e266a94cbe9323257a673ad52c97b0bae1c4cd52997d2645483666790152d1a5f746579abb19496cbe2709b2eb21b35bc6bb990c9f0f660c9ae5101adb2606abc0cc91348a686c7818f8b2f015b360c293112fb66ec2dc2ca3f27ce65fc805db45276549564bd870f0bd616dc31e89f534f212ecc5784d937923fa4bcb925533ee402c35a86bb370a292c50596ccab8b571488090d51e915b2e6b79960a37f46fc51f536b92f645dccab8f14adb719f4b6d54dfa25e537adebd5e32679589e2eb86f70c8a46a2b46dab92d1a3c0c77d9a253249412685198aeaa5769e4a70d4f32db24572abdda7922ba4952ceacc5933a93f8e5e08fe2acdb2f045ea966ca87b50bc8ee943528796aee5e09403258e6604622590d99222f0493b96ab1eb55e06d179a34a58f2f04963559f88e24a12d29d70b34ae694ab45d68b2d593c3e3898a1b1e1e1a0cc25959eae2f32447818efb1f166894d179716aa5f5b64acc9020b327664c81253199c924c62928d5331471699ecde81e534cd57ee9088c91352e57ec92852a5a846554a7f1cbd52d563d6ac8fdab92aa5696ed889a5b323d675651a8c4526566752807d0292dad61064599863308d6dde0f2927522f55ee68129b6309621374bdc9162b77704f4ddd535f81624d7aa1ece3d28794d7ebe996d737756b9e8709ae6b3730f7c1f9829f337156b68ae9632aa6306cca9855f394721dfcaf9529394721d2c4b79292acb71654c48510989b21c4c8fe5251978249428fec4b10ac247f2b36d6ab25856d6651b9211194e32445e09251331564be71f8fdf244a42acc974f17a3ba691c91293a09edb38fc7ef522b9c7a3f7c91596d51ed93cde09681e507ce0e0c79b8f16a2bf28d451b98ab13de19ec38785d30dde6d3451c95dd2c46114c8af914b2042611cdac84b92ef259b48845b2ba6726cac2cc966aa48f54cc51c4f17825a079407a8f172ee6491ac6dd25b34e55b569128e68a87b3f7c855943cb5eb6bd4b6a98db2cb64fe2cf5c46f03ca67acced891503a656b492d84dd25ba544aaafc95f0bae253a915d2252e9d55e69208fcb06f5457e7bd8f73146e27bc8a584b32b262bb48af574da81e399494f5b21afb644f2c39d09730e54616c6a9184a5a307949685097816202cc84b56d5acb26bd2b7ec29f2df9608e50d9266a1c7438cc115af5994a32bc51b992535ea5f72c39ca3f07ce4ffcc7a812b024e5ec4c395257a822495aae5d5cb2da9537e8519320a59b0c0c966529fa592503485f54a7946a1be48d4504193d24102b59d6b3014e5ac2a0ecdb521363724a0e5309947e) (ReplayFast.packedGroup 6 0x28e4b4e93f0ac3327ac51a8719315612ecaff984908ce1184946914b227e42d431399e2ad3b5d44b8d9465ac46571a9f8cd5717825aac9fc8d61188a32449839a451b6e372471a8e49282250e485c95af341a5cec96290ad21366644b6a8ca7244a679ca1098112d5a50c4a1a943b147228d44b784531ade4fc4b28d0e32ca251929f8d6ab178251749f88dad25d660c4b4e55e1946e12ec51a98ab0e3228e4af084bb13de28d4c558719147225bc22984dd34625b648d085d7229640848ae99e32c32579489b90252366219aaf0d6bb119e57fc233846122965784baf928d1fda60d2bafca3713de25bcbaf913f371e26a43a09456adfb47dc51c519bafa6451a865d247147247dcd7c535b853e02bc88d9758b64362f40c390a53641626e2ca989ab7af6f5c51c8a3512de114c9ad9bd7147228d44b7845321966f5c51c8a3512de114cc1286ef0ba644f4b6088db0b2a185c310919b326e5bf49dc519b827228d4377912b147225bc8cd8a372fda28ec949915f1479432e09c90cb2d4244f4470859535264ee451a896f08a65c54a9950cb946a0c7c51c8a373156432c51a98ab147225bc22988a90f12598491d94ff306a457489290212906238446e9619096a27dc89e91b1112e270a865d0cb27720c7ca41829f146e04e4d8b826d06fa0e0497494ab25465644a95535b8bae589ccf1935b1e1e5b6485b9805374a693c5078a05136626c44d5878721ea65f4946902124b669ccaf288bf204a4714d18862b371942de51c8a35146e62ac9b5535b947228d49ad91df1476175c85b8a3731564ee44f79212b52728e4454878926b1432e51b982d14756f5e51c8a3512de114cdeb9047219628d49958c911782311485c8c9918b2500cd4998e9146e484465399d5352e5044a1c95af34b6355c6b0973b248e469c51c935b216e2f54b5593f3258a69147878ccf2cda36dc6e08dc9215a679ca1098112d5a50c46f5909b209a477c738896f08a66f5c82399e32309432e51e93b910021d2c4e69791219542de51c8a3512de114c05782051fc244f44708595216e0a7c9dc51a7947228d44b7845337ae411ccf18d571782504464899e72872311485c95af284232649958c592806696cc089a9331d228dc9088ca733aa6a5c6b0973b2d5a491c1ee831f1b825aac09f813d234e439497989f71fee610451c8a3512de114c82399e324b66cf4b3084db118a6d7ac20d73f17aa4fccd2292c5286261045ea8deb14723fdc7248a351b8225bc22999e324224cac9128c451aae3244a9898bf04da28d43b19199291e5db42ca91ff227946661368a350ec61d7ca47976d251a5b9c8ff914cb17f5cf446d913d2eee1bbcc5f8ccf373a59b4abb8db721363724826943b14723fdc72496ab1b8228d44b7845333c6484499592252e7a244446d913d2eee4d8437e86f7317e191caf198d3373a4774d238e69233238fcc6a95b52da23fac8f988cd22fd610651e88010e9622cc4e698412de646349ae86fd0dee21cc8399b9ea333311451a8d5719222f04a3193f728ba35bc9498dacb6bf51bcd3984b136be6e62debca39146a114cdeb8a35265632445e08c452172326462c9403352663a451b9211194e6754d4b9411287256bcd2d8d571ac25cec923919920f62f54b5593f3258a691451c8f0f199e59b46db93eb1b82372485699e728426044b5694311bd6426c826896f08a6175ccf191df1ce24612debca3d277220043a588b3139a5fbc2ca983d37ad4616912829f2dfa3924dd29a4f239a50ec4d987871fee461487a928d28ba54846d6507b947228d44b78453060a41ecc3a80af227a67142ca944b277146669f58deb1aae2f04a088c9133ce50e462290b92b5e508464c8a3526563164a019a5b30226a4cc748a372422329ccea9a971ac25cecb56924707ba489451c896f08a60c7c6e096ab233228d483d98752ede44f48cd9b4d11be49628cccbd527e6691496294312e2a28f46d58801252646649828db520de35bc72495771b92410cdd5909b23ba5b34ca69aa5209a691c85581b331a639a49fd8e3f31aa4b249609aaeae2b4c9c18f826d2e1a0f7414f92e92e2a5f8477f9bd336a207643779bb09dff0e0477f5259a4b26be4d8953eba3ee28e2865d83d36bf1654daf5b3d947228d44b78453208e678c4548813367a204c09e813f063e28d48238a3911520f744b784532dfa432c9f59bab2dae4cd4117956b2e7a244c46d88d9227a4d8437e90e925016cf651e923b0e962734d738595367941eebed86ef283563a651c8a3512de114cc5598e9208e678c83d8a35248e63a451c896f08a6411ccf198ab04da04f4b6c93b91f6a5834be996d7227240a4b0a507badb24ee47da96fd26d558568d090209f6b1c64abd9a7934863ed4b0a9020a77328e451e94370e9622cc4e69a1332ad484e0578305147228d44b78453053e5bd4a2590b72dce484c4a6960911c226cc99e95e30c324ee2b9fc26d2e7d461662c8a39178246147fb92b2a30b392487196511c7e691c8c2523b947228f491d907b286d63a651a98ab147225bc22987190bae63a451c8a3508a625bcb6c98ab07ba41440cd83f32d9a410c8a59a792dbd414651c8a352db262ac8a59050b1d363a451e829f290a520c9188319064a60e4be9944b374a27b44bd9147119e26c4bb0918ab1d36904c7451b58976))) (q (ReplayFast.packedGroup 6 0x46444fb88b3146a114cc18896f0bae678ccc195e324b64cf485293c6a29b28e451e914d09ba0a7cd76910f248d6bb6deb8a3d229a6bb4a828deb09ba355c5e094111922679ca1c8c45217256bca108ccf341a60446d691e1244a392451c8a3508a646848cd8e7130b25f6c27e91471fc24f14a0e8beb208e4b7462c9b8917aa4cacdcf95a3260e35849b19a451b8236d499c92fab0b328e451a8453234245344b79858a33728d44b7919b30b3135494692df30b16926d7c9246b5db137451c8a3512de114c45484e509c2468496f902120561654913914736f20ddc09f9aeca29b355c5e09411192250e462290b92b5e333cd068dad147a6f5c51a8a39229a5f6cd2488a9053e5414c71941d17aa568c6b093632e7628e48c889f72ace39c451c88a91bd6355c5e094111922679ca1c90b92b5e50846679a0d302247849128e49221e4d1484b8f791ee638d499c8dc12aa5559e51d993d0efe25e49308f0b1196559c82398b72a11692651a914d37ae28f4a82919b232227dc51c8453234225bcd249bd7147a4534bed8a352a0a466c9c68deb1ce246444fb8d571782504464899e72872311485c95af2842333cd0698111b5a47849128e49147225bc6e09b6917aa568c6b093632e7663ac9e290971c6a554c6ea8dd72f2a221cdda8d6f24c25bfac75d6ab1aae2f04a088c9133ce50e462290b92b5e5084d0698111b5a478451e8a39146a25bc2298c592656175ccf18ff7260e496c962979b1c6a410c1a198eab49328ec3bf9a4924c2421c785931521e63f1496f849534c950769239b69adea5de4bac538db6f228d28cdc333066a0ddc8cd57fb9c7a39a495a96eca5f737248609696a29b355c5e094111922679ca1c8c45217256bca108ccf341a60446d691e1147a0f7cdeb8a39146a114c8a688a9053e54148c889f725f66f5c51e8a39229a22a4a82829f2c02355c5e09411192250e462290b92b5e333cd068dad146a443cbfd80b101662f5492195a31ac24d8cb9d8e71147222a451e910f212e38d46f58d571782504464899e7287242e4ad79421199e6834c088dad23c2489472493451ef23dcc99c8dc12aa54bee97d98e31ce228ecd2489790efe37ac9128e4924c21d84465938d26723704aa98e3506826da2c71c333066a0dd4be99138a68b39c4b008a3911525fec88790971c6a2f04cb38deb1aae504464899e7287242e4ad79421199e6834c0891e1244a392464c8dc12aa64b14bca934531c635bc7aa9a34a29b6f5c51e919113ee45327c3c333066a5f4cb5d514d946a175c8a6564394721d1cb21935ca29b28e451a896f08a645343a38f86a68b355c51c8c911baa5e54c7197dd37696cbe251927ab0eb28d40579875040a5cfc7f09b2ead2f426ca17904d28765a5ad97ca3512de114cd97934522794b169128e49348a4b14a189553286a4c1498c8dad28396f5edeb84d9226228e2cebd25b226e675adebdbd7147228d4cac8a39146a5d7c8f88a392ebe0a7c9b583df2dfa57ac19783312fa628d4229910f2342175c9ad9bd712de678cb6c896f374e5d644d989a3289643d4cc388cf20424a34c6d51f1a3e228eacacca3d288e4ee2c12cbc13576659cc128c58a56b392491292b4adfb333c51c975f26d6484414f83df37ae5bf44f58a3512de114cb6c98ad374e5d644d989b12ef21e1c87a928d2042656425b95e5267e5f6caf190cb03055bf64f58a3923ee37ac14f8a3512de31146ab8c9118b25bf499598ad33566e9cbac8ca724b626ccbbc878721ea5bd4946995717aa59b47f6972334e562e66228a351aae28e4c5c97d1252a575cd7750cba14a4cf2db2d15d22965792b7ed8ab2db2175ccd58fb4a6d75d7c51c8a37146a62ac9b5575fa48e0a7c51a8a3904da5d7cb7e9b652ade5a8426e89eb32b15bf6baf8139053e5bf48658a39146a25bc2298a3724920a7cb7e80b10166490c1ef83cd37ae432c26e91b4a493443cb5d91472492233caff91a10c5e4b94bae867d2c226d72cacca3512de114c2eb98ad229a5b04c23996b0c364af28daca37097627bc136829f147228d44b784530e3262acb6c85d72296678c8da995932d65782bafc26d2dfa37ac8658bd5053e5aac6679bd7147228d44b78453188a355c6488bc118b24cacbaf921136ca5864db28e49244a6f5c71a96fd1bd6355c5e094111922679ca1c8c45217256bca108ccf341a6044b5590cb17aa4fe46b0973b2d5a28d49959307258a3704a18943528764844d22829f07be28e44b7845309ba02c405992432ed65a749f888b332d636b44678db51b9242b484d99912daa4b0c38c84bb216a57fc8b591f4a587329c961945d2ca14fc651c89eb1fee484451a932b2d56333c4b78453188a355c6488bc127e2066c0d098bd3642410c8ac8537208e678c92d53f1994e4b0c9f85619a21e5aec4679619194e4b0c7f684d727de27ac51a92dd0a923f84c2493d122794fbe9f7981528c94fbe66790cb18b228d451c845312de6d94b0c8e492dfa37ac4f58ff727de12c42a395e30bae436a9f7c4d513d6370491292112d5631145e08c9117aa28d499593ef07be6f5c71a8a3912de114c6ab91633092118494695410b2a511c8bc90f52eee36b499c89b32a5247eabafca3504da0a7c51c8a370e3262ac25d95e1221e65ac26e88cf34624b64233914b2ebd3fb66e08a352656) (q (ReplayFast.packedGroup 6 0x410cad391752b364014812925b1f22646a8bdd1ab2be66bac51c93ff016202cccdc8a372ed60d848bd902d29c13f067bb8f9134554d4e9879352abe73ef451c895d23560794af992251c923ef46f58a3912ba2f04a088c9133ce355c667942b23560794a1c83df053e37044f58fc1024204b42f7812b18b2495c9238e7125ce4c84c9f99ab1fee3264ad78d6f13665de43c692b3341a6584cf0981117aa4b1c8b79af524226d0c6b0968b35de6e746bb942d3436508cabb909b209a50ecada99ab2af63ed40db9b752ea556d66538fe333165f446db8dc923ba691c73495b5256a38f471f8e3528c603d49f395a731ea5ec4bd7945d2b72410cbbd8193033236b49a39965116640bccf64fc193d6370414f83df244a39247de8deb1782504464899e71aae333ca1591ab03ca28e4a1c941b27fe3e145ea967309ba02c405992dd2d564bf4d0698111f824844d679b432a52316492398d32db225eccf599ab1fee68c49638d6f2672409492d9af532c24af46b0968b1aee50b4d0d94232aee426c826943b314e329c7f1998b2fa236dc6e491dd348e39a4dcd99272f6239c471a961ab7370f34dcd996f36860f7c0f2952931a6484405884dd053e37ac6488bc1079a6e6c0c997d32b2e4f9cd11934705da38d4821970b057e38f4bcd8dad2de13f0651c952b146d57ce51e874b116620044e6993520de618cd0990432b4e060c476912d27ca57ccacd91e707725de4cab8a3b1f26113c7c899e11f823efc940991b024225ec31d591ba7fe3e1426e92dd2a255bc662396f0b14f4b74c53991b0b6e55ecd3c90a529321a5caf290a32af967b66e092251c924ce4abb909b209a50ec8ee9a471cd256d495a8e3f28c651746d6874b10022734cf652dfb26a060a8b7ca370e3245ba7ded1f7147159ceb558bd517823264b398fbcac3756d4debce3d256945364629508a35746ac8a69bd7147228d44b784532c3628f43a588b322224d7426a928d25be1654913936109fe3e74cf190e124f648e492f82ad3581586e8a69bd730ad46ae8a69bd7146a46ac377961b2cb946ae8a69bd71aae2f04a088c9133ce50e462290b92b5e508451c8a3512de114c6679a0d302246ac51e8dab286e4a4c3a588b320ea586c8f097791ade4d746f597db1b824c14a1694e537ae28d48d58a3d252628ec8a694372ef228e445984532c361bdc37e896f0e964d743c6894506520e544a0893d30624eec15682ab05525b5c8a397d32056655c24d853721be48e4919950d10e6605c2cc8a3726c25e1480853bb8e9625bcd60919d21d64eec7eb9057146e27dca8e88ed0b2a12ecbc2923d201a43549769a32a9cb39c4a728bd52b4635849b18d772aee426c82693fd055a0aac15488b308a660c451d9225247e3df4c64952123824f1291fd23d247e0d4c93a948b06a23c3482f523fa60a3704c4f923d343636d46e491dd21564c7485f9a05281239a47ef8e3d1c6a0f74a1291bf37560d7c1ac8a371e9248fc25d96eaa7fb1d2c4b79ac1233a497c9fe565db0ae28f28e0d1692fa54ff6459845330624ff2a72ca35147a4a4c51d914d286e5de451c88b308a641d44b7874b26ba02bccf094e523820c147f082ad208e4b741029a9533c628dcb2e84712aad46ae8a69bd730ad533e99c87f7299d45368a684d937ae453451a8a39222e1654b7c8a3d2a0a0a7c8d598e3b1c661fc51d99bd221d46aedeb914d146a28e488b85952df228f48c889f70bc21bbc8d491ab12de114c29985311f663e64a5090252ffe44dc3a391b30f1a655c7d293a71f3e58128a6d2251c926f5c6ab8bc128223244cf39439188a42e4ad79421147228d44b78453199e6834c08914d286e4a4c3a588b320ea44446b7935d1bd6660c26e8dc1260a65dc26e97790e9628d44b78453053e5414a258f5105ca233c26a928d057e4b7c2ca92272eee4d849c28fdb1f3a6c9c41695c8b2ef36accbb91e117aa5aac26a928d2b464b7c2ca8d6126c6489cbbb93611aee55dc27f91471fc24f147ce92dd18b26e2490790e11b6a49ec91c8dc924be5a5cac583771ce1660e51c914d116628d422990752c365f6cdeb8ccf178250446489439188a42e4ad79a0d1aae679ca109811330636ac8f0997717aa568c9b1950f0dfa1bdcbee8e71252635bc6b08d77306237ac4b79305280628e4a1b878d08a625bc88888b30e96411c2ee893b25be076486a849b0406437c51b94a11e9e5432a01d4031b6a489472490c12d2e37046e45403b436678cc4f57dd947222cc229896f0e965f749ae561b947228d4229896f222222cc298961b2805543e8a68a39116628d4229998332ee60c44b7874b26ba4a4c51d94372ef225044a2893d3212500cbed86f72a1e5a8409c839d146e076496e8a3512de551c25d89f52f0a42d491e8fe92cee68b2a87d7dd14694ff68cf909127fa543abeed521315a47b43f789e713e2292aa01ca3911661d2c51a896f08a614c4913849b0b2a6ca2cbbcd571782504464899e72872311485c95af2842333cd0698111b56478451a914d252635bccb08a391166114c83a8deb147650dcbbc874b244a3924deb8c9912de02bccf099771b820ab462c9305352a4cac2eb99e328065f74906989f1ac255dc6bb9a1b1b6a3724b4b8e712e7e61d40e88a3725ba690acc1ca35229a28e4459845312de1d2c9ae9bd707be) (ReplayFast.packedGroup 6 0x286c51c998f310e28da7e6c713337a68c47e696bab1f74484c7d5bd7a8766f5ad35da6b147a4bc47de91ab24aa5bb40f281212f8d5bb651c96ed0f1a6552d35cfbd34d625ecddf56ed94722574b76591589b225744548a1f322a3f642f994a4b4d73ef451c98e723564e8c7de9a6b33ee0e740929191053e67749749ae9300e0fc40d083eb034661aac03ca391f7a69ac8c889f72db216dcc035bd79ade4894724968d24ee55dcdeb5807b4f2601ad74d9dd2a0a1c4426c847125b23e1aceed407147167de8c889f70e2213644bd85eb0b6e18d4cfb8471257a6772b76d7c908926552debd09b1b6a66446e48e6923ba6f5cb7652f1a3564bc4d74577daa0a5df48f25ae9860a69ac7de897b0bd61c3c2db9ae933bb1c3c2f5958712f66efc51c98e733ba3d54cd594c70ec64d441b79505147a1d2c45990e109466a5493d925f2b1569ae7de8a391436663c7de8a1b0cf628e48d581e534d6643492a97c7143628e4c8692552a0609b4b988a3d053e19ecc9984bb23ee1c444f684d9337a4db417189a7119e4af4d1c91e6b28f66f4ca3590da3ee286cb989af9147956f6da295bca0df28f4400906eaaa75474d73504b9aae28e49b1904b2aa55fd632185990ba65252c5dc64331756b0e8529ac2a6770794cde933a9f7b46ac51c81e512ba3ef4bfa812b024e6ad4c8698573582467451e925f0e9622cccc681e5356a6b0492f9857147a43ac197948b326a5f4ca8d9989208649ec57d9232b31b54748d597f502423ef4c86985703ca049cd5a919d0bde28dc38c8a3d146e28e43a59ac124be257447690030f1a6634a799587204a672cc305003947228f4459874b12ba54449c890e120065d2493d590da3560794bfa8127356a04b473881210bde3ef451c895d3362693c97399ab1ade355c5e08c9124ae3264923977933c25aac6678bd518b24b1cd7a8d611aee5044cf3942b287256bcd06981132c25a2c6f592251c9228e4c86997f1c6a488cda19aef1b82686cdce92a4a44728f46d59363260a38d46f592251c923704aa9590da48e2f04a088c9133ce355c667942b2872495cad79a0d302235bccb08c9933c25aac5ea8c59258e6bd4b458d611bd648947248a37194a1c64c8695872846488c51b87192b0e16dc6f5897b244a3924c3991911c6a27dcbe2981d1bae3704aa95223947a36ac9118db521825a5c6e08dc8afeb3ef48d593ff01665fd498c9aeb1f82570cd594fc19f8228e451e874b12ba0794d758a3709763e1496e962505526ad4dbb80eb0b72402c7c292dd07ba4aecdc2500baa3a497c95d900aac4b46747eb951c9f836bac51c8a3d11661d2c7c292dd27fe13740f2941b12ba3f048709625147a43840f282ad356a46349cf80eb358558967eb927b094643acb7f9625146e28f48708a3911661d2c4ae81e5233a3f5ccd4993511ca23b4d73927b1006410c251818b204a400c7fc91b927226194229977932ae233c7899b0f22a14c66cd59319199e2f04a088c91287246ac0f2941b2ce64bf4d068d572fea36acd6796ab17aa31649639af526c635844bd921133ce50acc0891e1147228f4459874b1f0a4b749ff80b3016213747de9305346250bc8709843194e3f8ccc59a451b6a43048388a3d21c21d2c26e82df229a40fcd5090252942441a838cdeb213641c41569ab5273e40acd7b500ba016062278dd9571e35441ec048759220d4c6651b97f5147a46ac7c292dd1f7a28e44ae89f509764c642d793b3370a6c2298cd7f5147a28dc8d581e5283628e4459874b1f0a4b749ff84dd12ba3f04c215071947a22cc3a590711c6a50d498c8e71324e3f5c93d84a323cd610e4fa8a3d11661d2c7fb984324b64094a4c9a94afeb3ef4c2b99ab248e0a7c8d593ff01663ef405883df2fea39c4c2b919113ee61cc71a8bc128223244cf38d57199e50aca1c81e5283659cc97e9a0d30225aac7c292dd09ba2f5451c98b124226b3c0d08c591b82329c7fb9a31258e3f8c8129af5331645346b08deb2e765ab496258b1992246ac0f2941b2ce632946578a3727fe3ef4c2b829f016602c41ef97f51ce23e148c889f730e638d45e09411199e50e497e9a0d25ba137451c98b11bd6419496e815f02ba3fdcc21897b345642d431488cf3692693a832cbc128223244cf38d572856604451c8fe31eaa3fdcd18954d1ade41946b0996133165ab46e092c4b16313744bd98b09f7b28e44ae91ab03ca3ef48bd81210bde049c9239ab5367246ac0f2917b024e6ad4923812b0bde04b4af98fbd14722574b2399a122f646ac51c812d0bde07940939ab512ba02bc88d993eb3435b64cd083df025a0794816874122265dec4d1806325bd6686cd083df337202c403192af2a360644d1159a1946e668438c915d2b11668651b96d92db64a3481099a12ed60fa4b6c8a372db6452c25d89ef0e320f7c833895d2cde68c446795b7229628dc25d97790f0e655ca2594e925d2457499f97d305ea6bf4d11824f361e06e49a955b7b6822534adb89b312ea4b94d7e862d2c5268ac2ae98fd124e643ad9cca3d0e9622cc40089cd20de618cd0992052086569c8ba912d27ca547480297790f0e1e34cab902533c26ce47df8f93089e3e44b4492812aea18ec96e89372a36681c26e884b10a246ea8bdca3912ba46ac0f2941b22f628f43a588b3100227348379863240a))))) (q (q (q (ReplayFast.packedGroup 6 0x4b413693e929f6540497a98f728b20abc80c54dfa346537c51c59c1a0aa59e49288801234628e43a5895d338228e445989e10e962574a88979122ad59e651c905524a23e1cabf9aff332e59e4990557f8e96278445984a712ba44bca1988e52afe165cd32844f08926184a854fbda12e0f6c14f951b034249aa97ac12d07064bd49f458ff824e6ad27c3da6d24a168a648b9a28af3316dc38c9798a9df53bc51c5459825a4c9c136829f25d251647c38a4924820b54c7f5459a5d20b9417a9bd328b2292282ad0551f7a5b8cc708a3c9f0f09b414f92e91f0e536ac70d25131c228e4b09812d2a0209b414f91f725d2649ca6dc12d264e09b414f9019248253ec52482f531ff07b4c7f56e39472494451e8fbd20aa2574b7196d929b657342f39876a9b70a7c51c92512c2604b4a80932704da4ba4c93934120320f5ca6d56e3adc64c0cc619738a0330f4480c538f89ba1364ab754ef889e548ca77938ea0ab69b49285613ac2628d2d30d9272a09455624c91549f7b28e49908a3924a23ef42f391a3372d3ef651c8fbd26415a6eb4d8a349f7b28e47de8a3d24a259e4d369250acf3175c51a85e715b217bc4ae829f330259e4cc09a61065e0cc482a921b2fa61e1ca259957227246f40e9928d119e40a424c84b7295a458cc2d9424acf359e4cd5878732ae4a3424c84b733c250cc8e698acb3c3496ccd191bb2fb61bd437d88cd117e07648e292dd326e188cd1551918c521894cd59a2aa84b522cd304fbdb31e28e28d5c5f30f1a2522d5bd45f356d42b67b090aca6db3704a185251a4a24db48d58fbd147250948c897790f1267828c8cfbd26da46448d59425278641bc80182ab0552699aa12d19126da0fcc8d58fbd278641bca128e35147a4c1451c88b30e9636ac908895d1782504464899e72872355c5ea96732d561364d6e92fd1bd65084c94877f1ade1c4cd1894d9055a3704aea9a95194e63bc657981132c24784a0094d9055246449b691ab297e6142a00cc591fc65004d4b97172aee426ca168e710652605caa9542da60a50b4a1a974f1ade355c6b08d7714724c7485f9a1f31f153667de84d90e2668c451c91ab278628f48c8936d07e641bca1288b30e962574a6c9b2f2a3a479ac94d1ab1f7a28e49e18a3d23224db41f9906f284a22cc3a5895d20060ab49f2925f3252537456d9a4ea9bb415451c506f9472286c83785eb243653743c499e0a9bb28e44ae94dca0df28f44008a3911661d2c4e69205307a41bc821895d2dda1e1c3c6986903ca212c42895a72a3a463492d8f911e895bb651e8801147222cc3a589cd20de410c4ae93e503ca569a9e1ca3923224db41f9829f27863ef4c2b8a1b331d4db67de936d2dda28f2d4aca3d11661d2cd4a96d90bd662243c399572f2e3f240f2970535ce6b0ca865003947228f43a5895d233a6b0492f951d200668629b6d2512322615c7de936d146e19ec50d829f147225742f59b410e1e66f426c910f28961b8c4679bbd097664cc28a89ef2c86496a9b6cfbd14724644928826d053e4f0c4fb9857146e1c3c25d96d923ee5b6c8a5936cb65f28f443a9b2ea32349448c88dab1aae2f04a088c9133ce50e4d3594c3284246ac8e4967331de60448f08fbd147228f4d6e8deb194e32bc98288b31f9a28dc908895d33565774c7d99251ac24d8ca1796ff1ade35dcb7c8fbd1472464451e88b3239266acb7f8dab1aae2f04a088c9133ce50e4d3594c3284246acb3998ef302247849828ca7195e28dc90895dd31f664949b1942f1ac25cecd6e8deb2d562f547e692251c92540c7a38dc11c6a311ca1a90c337ad5be67389b0528825be46da8c4732ce5e02b7fca3912ba4424b7f55dd9f7a472426c8713346228e4b6c99ab0bd625ec8c88dab1aae2f04a088c9133ce50e4d3594c3284246acb3998ef3022478451e9add1bd6329c6578bd5260a3f3451b9211244a39247f195dd352e35bc6b093631aee50bcd0f8db528824304738909b209a3704a1d8dc923ba04b4d2397fb01ea0e0c8db93372b89687e62c96ab194e28dc5e09a1f34363c0c7c59a2f2a42311ca5c51c99f7a28e4d358a372356501c4bd9bbf33c15be62f5897b147222cc4ae84530dde5be42ca85b3230652548e486d931096786cf09a91267557764bd8a39147a44bc459874b12ba1dfcaee934b208a5fccb7f87df0fba1f1c8709a950946200c93d92850e0e5c0a8c8cfcd34d628dc7de8a39053e46447a883f107d64acca7895cf256653c47a88fbd04da0e7484a55cfb79213644ae940712f666acc569b050e266efc5059a2b3462425497495cf204a0e4495e84b105da3fa417a99c92389425626c897b335662b43899a2b346211c4317902512064254a8454f19f9a3ef451c94f1060a09b4a03977ca9e353c4b7a8789322953c64bd9bbea56769ac51b8fcd053e37047a88d571782504464899e72872530ca109211194e48947248fbd1472316492b940712f666acc568c991bd66efc95998ef195e1364c0896f517aa3f8cd1d871324b66a5c6b79a311ac2658499c90252d5a35dca169031257a4794a789121188e6654cc594231fca55dc6db909b288237248268e7123ba50ec8e99a472ff738d4bfd4fcd9f7a28e450d8fcd147a22cc8978f192735651e0f299469f9b27ac7de84d9143669ac51c91ab331e501ccd598ad1f9a) (ReplayFast.packedGroup 6 0x4092b51d5bd276554beb6c8a3f139a1d2c400979112ba28dcb6d89ef0976690438c95ad2a5e68c43a890250b566cec9d98fd52d454e86d2393a0a9af28fc8ae89ef0e3212eca6b85b12ea61a9c51e81b7305168bed5c93631e063e2cd1797c2b48b2f04d22998b2d563d6a94cc81924c94f66b0693d8b79f2864de75b57a4a228fc51c91a32db26d5c40c914b21464a62cf4d09b24553fceb118ff2a79338d46db90ad1b92426c91591dd27926adabcccf7b0cd65e62928ca3924a267a4d3099c135fe66ac50d9856b3d367a489c925134c2670450d8a39332e6bfa89cd9c134c2286c51c953314724944d7f950524a2698489c99e9338228e4d7f829f21da464cb09826d2c5a0c14cb584d90dd60cd419999d128e64cc444d8897113252f4a779833204a3fdc4fb926b05764dec92194d1204e45249bc9021276e4552c19d8331f7656c2b16da6114724944cf484d92c5a1c4cd18902514724944ce08931286544e651b91391476698cc689a613382286cc2b58d1a4a26bfc51c5139b3d209b4ce0893134c249443758a3909b258b4cde9139360650cc81259e9b3d26344cd1947d34c2670450d829f222a65444fb999907b649443758a392c5a0d04c569b83204951f6d3086e13381668e92899c134c2136451c8adb12ba50cc375925b33461264a3e9a4eb1a36984ce0925131a2698437099c0b1a328e45058a15147a129c45986eb31a24384997925b23da6b34ccd87590e8a3c1cc5287ef274d67a6d3099e92256670437086d524a228dc3328adb14361bac51c90cf33320f6c14f8319064e692c4fb958532566d3c8878a3915b628dc33286d52b0a64acc4786e1143e1bac96c944b23ca565c81494a90daa28545058a370cca28e4d4d84bb23da4084da3873b2c55433ece09a610daa1b84cf48a3924a2286c51e88b3265e1bac25398d1219e497c4ec9736b69f0c6451d877f369e25e43b090d0ab0b25ecac25737947228f4459925134c21bac25398d1265e5cdc51b8665338228545058a1b2c5a496cd2a87452c5624dca86880535826b92867ca3d1166129c51b8665219e55148128fbb1f5a4e549da82ad2f0d433e51e88b3094e433c57d999ab3d367a451c895d3382698437086d524a228dc3328a1b0dd6497c4f08a3d053e692c9a089f72866638ca5459e994724944d3099c10dc267a414f8a37337a58d2a54db03295158d651c895d142a282cb1684bb2c6a580488793bf147651d4de35635947258b4cf4895d0dd66c0cb1a90252962512c88d8923124e233cd6859e98dd628f425388b334324cbccf498d12265698651c9a6124a267048d189b12db26d5e93290a3253240827f9d0a320cd40068008ff31fd5581651c87472c0a6d5ade3ca39296240943a39bc6a2af3e5c8ab5a61b4c2494451c95713382250cb4d5a61aae269849289aff147155c651c95712c264942ab8ca3924a26bfcab897a7330228dcc2b9a62aae35e9c4658a390efe4944ab88983305a11bc51b87612d226a143ed97b90b5a648c1ed99073495648ed7f8a38aae35e9c4658a390efe49444ae9aff053e25e43b0943308de6a14bdc95713246582abd3d2511472584cbd399c124a228e44ae9a091152226444d889d336267e4a91829f34de654484b89f7251e53b4cd598ad204969bed37998124a228e4ce09a0912ba227444b97a728663c8c2f399ab31b64152d37d25114726704d04889933f22574cd89a6f212e4ffad37d251146e28e4ce09a0912ba22a444e889b2a46284c50497a7286655144fa84bb34de4e4c224962f262a496c2b093290b5e4024bab5a09af4e35bc51d8e71199e355c5e094111bd6682414f9219330255fcca89999212e3ef41f883eb064a0cec1a1951b2a86329c10181fb033e064c0ce82f505e2316492b93cb2f1632e4de999ab2b9664746579427341a6494cb08d612d1635dcd0d942326da510415f97a9349951066d68db528824ddcdce557fa4326604b558bd51bd65e9c9128a3912ba39246b78a3b1ce2333cce092511aae2f04a088e35286655fc6d68dc112f65b64cd5969f18b2495c9e592c7309e41e497e942b341a6044cb091e120963bf4be190a90e3216dcd3c9569188e4a54d3b537782e24dda94ac6f90b3a175c32394949dfb3bf494a95b333fe6bbcc8f569fb356496c4bd812132165a7c26e97db2322668cd2784a109324094cab9631346216cc45c88af20361c348e29936a43369b49285a0994726bfc92857a7a4a2615cbd3505592ba6e642f68f22a5d74bac99c57a7b5fe28e2a64d4c92f4e4082a7acf731ef65ee2ab8c98733b559ce5e08c992ce655c492b59c1b38254cc51c59c1b3824944a7a973520a953d651c905524a26704a7a86eb1166682451a8453243228e451a84532fbe25948889020b4136824ce08a3920aa494482e9901053e473489794f50dd622cc253986d2c5a6f04d1e59019166129cc67912f29ea1bac45984a730da58b4c809a3ca0bb0ab482e831f04da665cd6d995f25e94176a7a90d52b4244bc401905d329e5ef4d86897312ee1bac45984a709b261b4b1698f1265e695481285410a8a1d6487b5a099472415492899c129ea1bac51c874b13c222cc253895d225e682481d939d10066b62ce0ca3920aa4944ce094f914696706ce0905524a259e44e988011f0e28e445984a729f247dca6f8383063e)) (q (ReplayFast.packedGroup 6 0x187c30d9a2b0eb2245448750c39c92324462290c3331635bc51d98b9356e5174d2390e3253d5b566488c452186662c6b78a3b31726adca2e8e3d21c63f7ca3396d52e9966fe9288a3f147266fcb119247146a3c2c2f185dd2b8d675631091a8b37f35bc51d8e7136ae626c51b9211199e32445e09247188a42e464c8ca7195e6494a0894392b5e68346ab8d612e76679ca1598112d5a37ac51c8a3512de114c9288a3f2f2266fc62c99d52656175ccf1927728464db4bac97792dea2f54b3696ab1b6e42b4a2f909b209a3704a308a3f1aae28e45e088b3260a20044e6874b2fde4774c4f93f7325d51866d69ab728ba438cc97545f9aae28e45e0945f28c236b4b77989eb37f494451f9b57248e5e446ab989b146e48446678c911782311485c8c99194e32bcc928d611ade35dc51d8e71282250e4ad79a0d2e76679ca1598112d5a37ac51a8dc1337e2f54cb396ab2186456c912998b28464db4c859b57313628dc9088ccf19222f049238c45217232646538caf324a5044a1c95af341a355c6b0973b33ce50acc0896ad24a228fcbc88d6f1aee28d451d99bf32ce456ca11936d2d562f54861998b14724a644f58dc1040639c46f5896f08a622cc9828801139a1d2ca1b9a372fd255dcbf7989325c244b484d8f01209a695cbe88db71b923c5c724960d2fa63f84a2599e325566c92c85cdad1b6a42b46e4909b209a642c9d093c922d23922c85ca3924a228fc94c89eb313628dc9239791040628d44b784533216175c9e28fe1026e04ccbbb91d9219a1654887928d36ba450c2999b031036675a9e4cdc91c6a4f24cf497d12f1247728b4d16937894e866b78a3b1aae28e478b93a11baa375cbca99f1356d66fe05799bf026664c2bc8ca39146a25bc2298a3d277222cc40089cd0e965e442ca85dd2b1e4a04835589ba48e28d4c4d9b65252628f4d248a39248e28d48ef9b65b136491c51a925114766d94d7c9632b6cb491c9288a352c66626c51d8305015e28e4a259758a61728f44e6930ab137494451f89ef1472491c51a896f08a64a64c4d928d0e325b642eb9a3136ca678ca5090250eb2617adb2db65204158ce51f8a3d277220044e6867d2c654a7e7348e3f253d491e51c9251147e47dc9238bc136ae0794a70812d28362f54b558c912ce654bc9aa8ccf18b26aecd7a941128724bf4d068d571ac25ceccf3942b30225ab451c925125a2076496e84dd34626b6451e8dad26c64db4a80820727465e2c9088a3f13d648946f5895d12f65b647fb93a3040e02c4059826d025a0794b32982f3102598c866901f06fe4ba4bf39bd331525d0c92583ed07c660ac15a911c9fef39247fb99ab33d64ce492d90251ade40c4c538d7736f6329c6da8fe3215a662c84d97d1209a6adca1d9a471cd2503c85f940d25924ad471f94631b82517288ed11d34296b6651f88b310025d544e6874b2f226b644f5897b2db245d44a196652b8954bedab94e103ca04b4a0d81d925ba4b4426e9251147e28e451b952f2a555e2e7818efb2f1652cc1f1982b344603c4c1354e1a9c266045e08bd52d566d5c64894e126aa495c64c8ccf18b24b1cd7a9411287256bcd068d571ac25ceccf3942b30225ab44bd9211147225747389251147e48946f581e5305a329c7f19a453316508cd438a3d1b5a494c9b68db5215a426c8269aef1aae2f045ea96ab36ae3244a70935524ae32646678c59258e6bd46b09411287256bcd06973b24a24844c168ca7348a508cd438a3d1b5a36d485699e728566044b56936d1bd6426c82681e524a628e49ec85ef2c8e419c6b7954ea7b3355c5e08bd52d566d5c64894e126aa495c64c8ccf18b24b1cd7a8d61282250e4ad79a0d2e76494451f9211305a329cd229423350e28f46d68db5215a679ca1598112d5a4db46f5909b209a07949298a3903b2074c96e80b301624f64aa78d6f08de232c8b18ff2b5df3924cd593a135de6adcbe88d6f25ce17bccf55163896e458aaa7cdeb1b82553ad43db5729c24d5451c96d912f625749288a3f13d6079445988012eaa2734bf4874b2f226a1c5079935225a54449aa81e53426591c3a589cd100222cc0ec81d325ba137405980b134624f64d6c9174b42727343a588012f2222ccb6c897b253225749199205342645cc88090a31f7223bc2d98f7508c22444910863aaa233fdccd59025089e5444b44893f2ae61fdc38692ed2de63f0c423512d8e96273440088b3253225748ba912d33966b648b99ae2b05b2f045ea96ab36ae3244a70935524ae32646678c59258e6bd4a0894392b5e68346ab8d612e76679ca1598112d5a28e4b6c897b2422494451f92991ce227ac9128deb03ca60b425d9a410e3245746b798d7147a36b46bb81b724a64d8cc15936d01ea38d4a1a94091aae28e4d0d999524566bbaa04cdb5215a426cba79443217e5034a048e6922fa38f4d5b8f6118b2694cdce922b188d3d867b091dca457175cbb259e9a15a67a2aa7ce3517aa39c46ab8fe3348a662c6da93c9215a3724be8909b1df6553c91554e1946e28e49288a3f25325382ad6cf032965690651c8a3f253222cc40089cd2fd26904ad6867d1e3554bed188a39305e5b6451f895d146e54bcb6d89ef097628f48a5918f146e27bc0f2902d0f0e52bcbe98751322203ac2dc96a33055463e8ae9021231e5624af289412c0a) (q (ReplayFast.packedGroup 6 0x27ac8828a3912ca556cb8f9417366944164f580a722ca6ebc51a8a3912ca556cd9a8a3514724414dbf91a332ad6dfe9849165014e0bdcaa1829d054228d451c9baf36fe286c4bd8f152dae079c0e95b35947a274cadd8f48b1bb078cc6e51659476498cb5e58b3b16628faac9d59322c943be8778a38b5b728f4d6d93db23d557f62e987132bf95ba6b7496e736694baeabb92eb21596cb68669b2ca647578c99191d125ba4a42bcfd79f20c25932badc4b737314b2e51a8c4525953e9e4608fa6aee3191cbb850fd8bae1c644bd85b713ea43fc87e8f8b373e62bcab4975b22325e4a77dc9652ab65ba6b748a3ca85350a4dd556e5b57a5b92b22d0a522793d4e7a98a34b58f12c4d6352d7946e4b5c8589644a87f4d8cabb943e9ea711447a956e991465ba27c5c5d712f64aa2aadd55b14695b1e51f96c72d893c0e7818f8b1df65122d64d9253591628ec519586a82b4164a0a56e5adca5964809954cb1ff63fc0e94efb9e063becd12585f93ea6e24bdd985eb2132824c84504992f64122856d577215a4c14adf4fdb9fb64742d97d25f365d48967249224b4d325ecaaf5555947e27ac8979554a9fb53f4d34519793c2467a840c34306924d02954d2a9156e4202912ce35244a465a7b6cf6d33e9526e47d8feaa87f426ccc8943f263a42fcd02949b33e947766f5909b1b824772a8dd2dd0e26546aa7acf7929e9471e51a895f2db956fe6d699d8adbb28d4af196dd20494776cc88dc933ea4774a0595bf217e39948e35183af2e460ace7ca3d1ef23dec95e99cf3325465ea1d9196af333dccbcc52cd8742081c96656b99dda5ae2cface6933e9471e73891c6a63b39c498e54439ce2510aa05ce71281547868f09430b5cf2874171568fad1e28fabfac6ef2fe9628e2f598a2a083233482058bb8ffa65c2cc9d9931479460e8c19020ae8b20044e68a1b2e896d3651e8a35369a1bbc2e998bb35cd4d8e80a93631ade419c6ac5b2bb65628d2ac1c7432519682e3c89a0ab047608c51f5397947628e49cb9582b1cf639c51c51838b62460adc9db9324a228fcc128a1b331e28e2dc9d825372628e49288a3f143a63cab9cc95d2e715ff6bfe8a38b7276e4c9289109146a609451c8a3f13de286c2f58fff2db20794d00914b29ae5b6adc9d82524a26e4cc129251147257ec51f89eb14362574b9c929926921e34cab91711ee26692afdd109146e28d4c43982524a228fc51c95fb304a494451f8a1b217157ee8ed8a3aa1734944c1291611b5a28f48848a351782311c85c8c911932329c6578a372bf6355c6b0994718b209b438984d917aa28e4a088db51f8e6d649d191212d5550466ab8ca71782442462390b9192232646578a37146a57ec6b09411294663bcb9d984f20f25084c0896ad1b824944c1291611b5a4d8c6f58a391b9242b484d9161147a28fc4f59349244a28d44ae96d92e724a64cab91711e6e6d0cdb992671c6a6e74b68943cad574af48f253a3946a4e8c13696ab188e2f045ea8ca7146e6d64a5c912118d631b47d4930103ca6a248f299cd00ce492c10391c2b28f651c51b5161947e27ac4e6880123d144268848a3b24a228fc51c91db30494426c1285d314721bbcbfa9251147e44248b08647292a16549dc5109a21209b4b7a5109a4a228fcc128a39221228e49288a3f304a1bbcbfa84d90e2668c48b099bd04da479495e984b204944262e986ef2fea28ec23791093476232cb1190f30eaa4e2c8d685950c2a5252c25ca1b2db2612c7db914b0f0e1d44a575161947a20044e69ae6ac47136423796231196458425b94c8b04b609451c925123ee28fac12d82536ae28e4237993cb6af494451f9b5714726094b11989b146e48446678c911782491c62290b91932329c6579925282250e4ad79a0d1aae3584b9d99e728566044b568a35252628f46d6936326da66fc6f59af92d56420c6da90ad213641346e0966d271e28e451a845312de1dfcc3e93d5147e5a84465846f227a442c2eb96272e3a1654b6092ab140a452c3249b6322764002b36cc59265659b4b4e8a35252636b4a2e8db5356e42b484d88cb147e28e4b118a35252628f44b784530efe175cb1390412e3a61f4cf18a05219242ac7ef8e352c1a4d7c8ff913d255655742ca88df11b655844f2928d1f5e4ea27efce3d1fbe39a4a0790bf281a4b24732946728c6533cb48569dad3a5c6c946535fac1a4d7ac12d247188a626c51b9b57337e60949088ccf19222f0485c8c99194e32bcc929411287256bcd068d571ac25ceccf3942b30225ab46f58a3524a228ec6b78d7722b6508ccb48c5926565e44d7c936d17aa59b4b558db7215a426c8268dc1218637046ab9b57313628dc9088ccf19222f049238c45217232646538caf324a3584cdf9825146a35bc6bb915b2f2265a462c925114760e546ab921119222f0462290b9193232bcc928d61282250e4ad79a0d2e76508c51a932b35f259b46db90ad33ce50acc0896ad26da37ac84d904d2d562f541368a3912de114c51f85d72db2589c91292992ade36b4d5b90ab2daa38d418b9bbb2c1a5f4c8f291ff119e0c0c17f913d235241042ca86492042403c81e50c39c924894a1d90c31b5a55bea1b89412ea95e4692392512f2228facb4d89b146e491ccdf8a3524a228fcb5099692ade13744f58a39221625ec2eb91a90c2e) (ReplayFast.packedGroup 6 0x28ea8b6c0af3032082c81c8a3725ba60dc14f8a3d05560aa4872902722da59a405782ab2c82565ca3c8a3b130653dc51d928b147159068b690e5015e0a7c51e82ab0552590451a8a3912ca5facb208a35015e60648728a3912ca082ca7b916d204e40e451b92dd306e0a7c51e82ab055a0aa44c198c72bea4d0c870924529ee57d44c198c71472409c14f8a3d055a11c402493d32cea4e5c2d89bd124be6df4d699020a48b491498d953b21e612ccd6f9bd124be6df4d699182afd728ec1828049265a491498d97eaacd316dc4fa96692b2e3d5451d56699eaa28ecb348305009228d49228a390ba64c6c4b2932d2a7658249ac95750e7e25ecbcb9765344159060579819041653dc872916d25ba0a7c51e82ad2c8258f401d8a3b08e203244c192792a72438451c8a3d28ee59d42519238a72f28e48708a3b2aca6b7c4678aed09664cb49cb516da1ca409c0579819207228dc96e983714721e1cbcb916d207212ec51b58cdb726029cc66812b024e43949318a3b2a3653dc51e97791fae28e43c687870f121d2cb7392f7240a233cb1c90e0b19b5de4dc99837014e546c26c9a31147a633451d80a7339e3d22a66c1d3299a3d1cb2554c5947e27bca625b6d947e6db4c004f359e6a66b2b97d72f203d5b968578c5926565b92b00d60105ee61dc51e57e5947a08bca43587794721d2c9f25baf943651fab2bca350706595acc9d2dd0e1e075ab7bca3d05ee5bda7bdcf791ef6664a930c9f707e649829b9ca35007a05dc9b952cb98b24b2ad08c4613422544aad5c2152b5553f66ab94fca2cb28f487085272d9169b6d369165375e61dc15482ab2ef60a7c51e82ad2fca5accaaa85eb2d7a07ac05381dd2a4e25ec51c912f1f2a6b5cacf90e52ff20a7c51e82ab21ca5ec4cef819d21b15fe681597f934fe606abfcd6b32aaa5f94dd79877053e28f451c8f95055a51a2acfc26f12f6409cacf963cb5af28f4d6b97f8b0ef69b4c3b8a3d23d65554b59897b0bd64c24ad09a7f21a94c26c3b8a3d13c25af40539309375e61dc51e95552e6a464cca898b3331e0b8c1939597076261dc51e95552e6a464cca8916503d6029c07a90c4b31f5554b599baf232662cc18f96bd014e4c2451c998f0dc225ecc3b8a3d2e6a65441d897e51f2a0fcc8e691eb15f65b9c2f588cf060a5714b5e97e52579571681295c50e8a409c934927b097a410cbda58b3b0ee28f4aaa97353166464a8f5d19330ee28f4b5e80a7261228e489795552d6625ecb7397e50bd63e548f595a134fe68f28f5dbc9239a28f4b9a91eb21c257247a4925f13be27644678ac3117e5a3c171977930a6255cafc4f95a25e17aca93846121b665b47ca995729c5464eb5e80a72612550c51c96e730ee28f4aaa919313c268a44ae874b29a663b486a878d22ad4c26c3b8a3d14726b74aaa5877b75e555405396bd282e287c2f5987714715f963899555b4da4594dd795552fca4c24b5e81eb014e5accd459ba11e8653dcb5781d7356a654496e89f707e6067cd28906d3531694651c912f12f6693cd149a51315a5de43c694d305c66a3c8125555afca2784dd796bd22ca07ac0538f4329ee5abcd5a8a390e962574aaa9543349e68a4472878d0b2e4354c76555592ba3c8abf2d1652d7a6ebc51e80a7282e28e43c494f71e86693a984d3092fca6ebcb5e91652aaa28f2984d309014e5af4dd7916503d663fcb599a8b29ee075c96e9555147a274c51c96e908c225ec897996d34224a34a8957e593a6029cdd7916503d65af4b598f432aaa53dc0eb92dd208228e44bd85ad225e5f9499091d131ca119c50297ad28266282984ca370cd653caaaac0a729ee3d0ca0b8a19264228e2dd7ca39375e28f4b6c9554b75f28fcb5e916503d6029c17b9baf2612550c14e82a12ef6074ca359822ad7b28ec93196bcae8f228cba3567594761dfc4c192792ce95d1e40997472d29441605391db220a17bcc2e51059306476c7a1928aa2cb4594b598f8b146945968b296b3146a175c882897b21fe28e44b2955b2f3228f489789f5315e12ecab490d52e32635abccd6b3014e5e64b5990fcaf33505cb898a3f0cd627d42db85d70e325e64bdd985f32f65e4a882ca39014e45948828a3f1df65e8ca0b8a3d2b76200cd1355bb946a28e477d897b2b765de48f155bb814e28d48b28a3912ca556c8828efb2f4628fca0b8a3d0bae56ec51c8a35014e45948828a3f2d6628dc77d97a3282e28f4c4589652ab6175c4fb89e713e2683c46788bf265a47acd5889df21b2461cc1c87a52ab156eeae48f49119a22fcadd89d913be461ca535a0f93e22bc44f389f7147a43844b2897b0bae43ecbf19a0f26461d14d5888b11156461c8e885b332f15e8e51a897b0bae694277dc0a7146a459451c89652ab63bec8828a3f282e28dc51e988b063e5e8cde680a7282e28f4c45831f04da64b49939adb147a622c18f932704da029c4fb91cd21b20aac15491eb1ec646f2d6dd5c9119e6b6c17382ab05520be4c6e5a27946a25942eb9a2722016376b6b98dd2e1a292277dca3514722594aad8efb22ca09b451a8a3912ca441451f80a705ee0a7cc0f999705de233c2ce972120fa227444c9ac7335d3bee51e8efb0ffa228c56090f92a1946f6b5985d7014e5b5c8de98dd373e57245789a0f232e0c7cb869428a20b459451a80a7375e)))) (q (q (ReplayFast.packedGroup 6 0x596e7a88a3d372669b40f390a50b32165481290e134e21d24b2d88a50ffa54dc873565b947a43848129a892f7e6e4cd3681e7014e596c7fd8f4924be6eacba5907703060ccc1739243208602f4b6b88cf26f24e7ca5d9818acb728f415690d52f6e0b94233974b2a26497c289927aad8328f4dc9967b0a0a1424281850b09ae5b04af18871247228e4b2d90d4b39f3d4451e9b932cf6029cbdf91fd0a16135cce7916d1ef5673edc98509312228e28feca3d23fa673c51d4f51b72669b4c1f90a5053e079c9d582f7014e6a24bdf8f51206e595426d914d29424df47be875925625cf4bb5984d2d014df6af190250b5a4df2ce7d9cf257a62ead44da89372552362e98a1f12be52328b6c59521a96a26d4480af29ee45b451c911b349d6a26d4493d7286e28e48b680af22354f5e9eb8a39351225bc8b680af147a5bdcbea988d2e864ab451d53d7a2da09d49eb8a3734c627bc1368a3b36366a24b3d80af313a57d4bbc8a3912de3dbcbc1916d04ea4f5c51b9a893636698cc55826d147659ec057989d2bea5de451c896f20524084ba8844b32065bdcba1850b23015e0eb6b98370cf65e0c3a5880121de232cab25783947269b40f38a3d2dee4eac22997432f063c12c81ca393206576ad31da8904da28ecd319857252628f2d31d16d04ea4f5c51b826d34c628ea9ebd3d72c0d6a2651a9887146e6a2485e826d34c628ea85eca35310e28dcd4490bd240e28e48b6940725ed6a260578a353512083c096991922da0ca4cd49af127ea4904dd18fcb06f645b451a99a936b628ec51c920723b645b451a99a936b628ec0578a3930ae28f4a7b8983330a427add1c3d905f26e8acd4c329147245b4cd4984d268209b451d920723ae28e29a0d34130ae497c51e946d1146148c83a59a9815e6a241079887146e04b4c8c916d3352481cbea97ab147a0bccba29492b353621c51b832922da66a40579a89041e04b4c8c9207147228ec3be88cb2af20bdc17982d72a7e28f4a499ae71f4e682cdb99746aaf302bcd44820f025a64649038a3922da0bbc18091d729270ca49a0949307b255e2b3dc5ef0ba660da8b6c0af053e0aa415682ab147a45b4bbd96d7146a411c51c89652cf628ec18298a3146e5304d5f979d237e25ecc69932d0e964c7ccd598b521c2481446f9890af3b628cbce82a9055645b4b6b98d3015e69b40f382ad053e28f415482ab22da5b5cbbd8a3536f228e43a5967b14760c149969a572cf628eccba82f9053e36ac6e08a3d260a69b464882a9055645b4b708c5920b25dec62290bb146a4cac8e795af282a355ca1098a3146e4844653953d362249b4a298e351bd650d451c8305015e4cb43a59abf1ade6584a6096d712ca411c1569ab92aee426c91283f32b56625c50a86cd1416442c90b939f240a410c92f97b324e66dac7865897b4d228d2bceca3734da5e741d99896b1a728e48239779349d695e51e9a5731a621d4ace939f24be4f7a786cf0d22456afe15482ab22da628c51b94c12dae637c51c58a3815e0aa4155916d2dc26274c519abf015e0aa4155916d2dc26274bbd8a35208e0a7c51e82ad371227d47a45abf85520aac8b696e1208e0a7c51e82ad12f616dc4fa9abf318159ee51c82a9055645b4b6b977b146a411c4b289832cf545b651c895d053e28f451c874b116602bcc0c820b22da59a496997071306411451c9039146e4b74c1b877f0bd63e5c9c8918105563bbca459837053e28f41569a1d2bea4e5cc3c9ad4b43b28d4d0e80eb0b724bbc78890850f861efc32899eea08b5c1c51c92d3015e60641059039146e4b7414f8a3d055a0c14a7b8983265a41143ed87c50f821f1c8fc887525055c1e51c92d322da02bc81c9837053e28f41568a3b060a4cb43a5970724be48cc51e902b0a466a9cbfe5707815e69b4c1b981903fe59a49698a39147653dc155916d1dde522c0f392dd2e0e0c144ae829f147a40e451b97452c3e6b841569bd127824d4481c8a37015e606496e820b29ee11c4aab5351a6a21d8c8ca835d00ca5dccd0e97b3214a3d4c7f5912921c16b864bd839535c264b4cba82f9261d5c1e51c92d322da0aac777966929165c1c0579819041e07fc14f8a3d1df26efcb0f95ed147240bc969916d05563bbcb34948b205602bcc0c820b207228dc96e9837053e28f415681e70e9625749ba83dd1fe26f442dc91650bd6459c9b99084a6eb4b4c155916d1dde59a4a458a3912ba0a7c51e874b015e60641059039146e4b74c1b82ad26ea6f4492f9469147260dc36e86d71306427aa34d4690b5652dca8c9aa8a8d340bca345375a05e40acd369039146e079c05791650b56459c51a80eb007a4dd4a8a81770dae4212a8ad51535526d147ea904f11c557b651d83050086448caf68293052e29241ec82f937460b9cdd689712649459651c8a3d21c24594ab29adf2d06233c259932d254d6efe81c8a37306e0a7cba28a3ca5a745b40579819041640e49699836a2cb28f487084b935be6f4492f916524094b4e8158a37354e4b4c4bd9bbea5a728ec7b792d2acd340e451b98372cd25de47aa8a3b04da28e44bd978cacd340e451b9669060a40e451b80af3032082cc1b92dd053e28f41568a39265a628c7d58f79146e27d42db94a137193eae51b89f50b6e28f487092391f564094d3894a11fea25ec48256699eaa) (q (ReplayFast.packedGroup 6 0x410c291852530260aa41559b8733c644f4c10918cb0276a24dc99a6d014e59fc6488bd5199e5b94a6694f736c235bcc1f930512be3c8cc095821a14a6082b6ed83f23124c14a66895f3726029cd3694f722064b740f3887121c25b742cc96af356a604cc8499412ec644d4da28fdd27ce49fac09cccf372669b46489a8917aa4e1ca1c967f203a56bcd069367302662346d59015252e533405394f71bd650d4de7943ea6c760fc9828ccf372669b46489a8917aa4e1ca1c967f203a56bcd069367302662346d59015252e533405394f710021ff46f59435287f3704a1f5b619306498cdb0567db5126e4cd3680a7299a60fcc46967d260a333c6488bd5270e50e4b3f901d2b5e68349b396e530263164d5e8dab29ee140c28584db1bd64d8c94b94352876136c6f5932b1b563704abb91dd213653f4cc89a3533ea502c85f9a0510022734c559583246546264af9b93014e53dc88192dd307e6a242269a310c8e142428584d50c1e1654bfe5437aef250da83fc95f1c9225ecc9f907f25125de48e891892fc6192446688bf2e066112aa4c95f1c9255244bd92a924fe4384a4d5549aa9249facecd9d91e0653f2ca8db9334da59fc053910335124204ca8919d2d0e3d5c7af81931e764f3c10c944d25416f3ec1f8a390e9653344ae988d3726029cd3694f722064b740f39a8910026f3c4e690671476550cb73930d262e618cb4995d3288e60fc51c874b139a6e4cd368801014e5334b3f9bcf29ee419c51d96e72d266234c319543261a257488192dd03ce6a24ad399352ce24f9447681832ef240141db9aa3204a633446784611f2621442aa5447946a511c1ee93850306569485281931ea623bc51b90052b7a40942d591d4a88f28e4c3189cd0e9625749f294472ed2655c2308f931f42544ac46ca39311a6e4ca6680a729ee1e244bd9af2b11b6e4c17b829f014e59fca7b910325ba6a24c46941705d25de451d88cf234a260c23784b1299560fea669b9334da079c51e829f07be60fc17b8069372a5bdc85293812e863c9c7a59023205e5f3401e8f09147228d488b98372cfe3cacdb790470286443495f852d211e5f64bf2972f2ef21e24b5c502fb72669b40f38a3d372a0f7c14f82f700d24e0479396f71e96408c06d902f1e5a53342b48f3f28de6a0c51c546fb5126e4c51e9a6d014e136cc1f90a5299a60dc88192dd29ee51bca8984bd26265dec51a966b0c3a66da796db9334da28f414f96f7307e0cfc79f8f2d05ee0f7c03493811e9653340539a89311a505c174977914763d74d25945b061e513c849545ba8b63d948818a1b1fa13d765528f5d066e516ca2a8338a05f6e4cd3681e7147a6e541ef829f05ee01a49c08f272dee3d2c81180d901b640bc9d58f59014e6a24bb5909d147a54148fb8a38a13b505c1748a3b1eba516c186909d288a0b448a09b4524c20712b81d70326195336a669b93014e6a24ce79a3109b260dc903967f208e6e7c51a54cdb72669b40539a89299a28d48a297252ac6501a8a2db93299a28d49039a89147a4514dc89147351a3f5cace977904da28ecd1d8a3d147222ccd2e85231f615676a669b91228e6a34d449b93014e28d490384d9147a45147eb97b72b3a4ef48125407b726029cc469207280e28e2ab1c29f339e09b4a3c8a3b27ba11bc4659562a77b28f4dc99a6d1fae28d40f3812d277a5dd27d8ca3d10e249eaaceca3d094656747d8927aaeeb5dd4d1f5a8da28e6e44a668a35372628f48a29a6d03ce04b49de9a89240e13640539a8d339e0ca4199833524ba0cd41999147372228f4dc99a6d03ce533451a812d014e6a3492f89cd24d65efc2db85b3146e064caf497b3248651e48709043017e409cbdb905336615efebdf8329240e1364ce79b8d23fa5282dc6c9f73719497692e97bf0b6628d451e9145240e5edc9d2525da4ba09b4a3c8a3b27ba11bc4c395812d9d4976bdb925d203e017c9ee84bd2b3a409481a9a3f21ae429cc6c90a5007a4dc40c58f35292d56762b0959d32e246ea92eca3d146a481cb1e803b08e2429c812925d2b3a65c6467888f32e1429ed1f90d731b2429a9d2ca3d09b243848c6927b21aa144c9d25147a99a28d4dc99a6d03ce04b49de914737260ca405399cf360e28e28a3c97b33b56e46a668a35372669b40f3812d277a029cce79b91228e0ca4d838a38a28f25ecced5b91855a533451a9b93147a4514d44920709b204b405399cf21c25bcc92f97bf23fa3d24dd59b912c7a11c4a8985130a3e48e2d83ca3d12ba566a9deca352cae02f4ad3559bace2566c92f9817277a28dc4fb84bb0b566cecd8393b2a99b6e4c05394cd339f4b743899102a99b5334d449b93339e481c26c80a7025a451c7a88a3d2cf64534d01965b14725fd4ca5949526ae4094d3887ed230d5336dc99a6d339e481c26c80a7025a451c7a88a3d228a59ec0f394cd2f7e47f4a50965b14725fd44b79495204a69c432486450fda57f415682e5017e569c47455fd947a60f4afe89f12e05673e7a899cf2d826e4cb3d965b312254dcce78f512d82596cd4497bf29426e4cb3d80a70a5a149429491470a3a04f409f951321ca28e497b896f119e5b7483591b32376633c30e861310b6243ac48d891147154dece78f512d82596c51e9b932cf654dc43891c6aa6f28f43fe88a52472148c292895f2279) (ReplayFast.packedGroup 6 0x6e4c05394f7339e0ab44018afb349e6c14de4897b2a665de4cab8a0b0dba1b84a0b96e71e6648d42d99ac1326e235cb61920124f56b06dc982ad307e2004d60925f233a615c57d874b299a25748c49a8935ba029ca7b99cf2cbe5b6486a859120ce686451d96e724f64d6423090692a254d669ac97791e664804812852323714d662919358acbf0ab44009ac124be1d2c4ae88e4aa6b60fcdc980a729ee4624a9a86dd0dc2597c7b490d50b2a48d27b4cf69231254d43669b93014e53dcce793871ee63ddcdcf9481308d4e1e9c3897b33b66e4c0539a6d29ee4624a9a86e12cbe1b74c1f874b03ce43848cf83dd267e429446f9a7ca67f48d4c0d84b7267e4f849c29bab1e91467e83e90a50b2a606c25b933f27c2060c92f919ea0fb257483e9235204a527cc0d5387b5122f549c39b9334da3244a1c91832986329c7b49211231254d437086cd299a282c50a8a1b307e6b746f5895d014e53dcce793051b8241e40f39857237e0fcc6d58e35265a68c4bcf927d24be605cc048331065e0aac83390e534be28ec6b7826f203a54f4d88941f24da514ca1a9b4b2ef6594cb2784712e4e48dc7909035204a578c2cc98cb2d4d6d2e80e953d1c6a6b746f5895d260a3704da592cb242e6a5c80a957721365d3c98e90bf340a67d4cc895490b2a41fa93ed32d34626e4cd368f69231254d450d91bf30ae6a2405394f70dc2597cc1f895d35ba673c0f3927d08e211bc51d994521d60aa4155995b369949f63a5895d0aa649f425b97332a3a552c81285951ff25e3acadc0a732b65decd5995972c7968c68c495350dc26e4c0539a89339e68c2996da893726029c8c495350dc260fc3a5895d339e233c9969b93014e22fc7b491892a6a0fcc5058a15307e53dcce781e713aa605cc0492cd230e0cbc155847134be436a966c8cb14764b3445f88cf07e646243668a0b142a6e4c0539a6d29ee60fc92f89d5302e60248c3833122454cb6996846108a2544c7cd953aa65b6e4c0538f69119e53348c495351436615c8df983f0e964cb443a919ea65b481499697792eb1597e3c6965eb28b1d2cca28f80a3073da48c495350dc21b34a668a0b142a286cc1f874b35126b74dc980a734da53dcce784bb2a4a460c51d941732a6544c8dd8471119e22fcc7391892a6a1b84d449953097646ecd5a983f21c2212442598c93129639eb79925f13aa461cc7392cd302e0cc4d609123a1ca09bcc22965322460be49279b6b2439654eca991892a6a6ad4dc9983f014e53dc8c18f690d9a43ec88594811f1543ee25d983f21c243eac64cf69231254d450d91bf319260faca9dab5372660fc8c494cd35126b7405395350dc2549451d941729ee460c7b486cd141628543a599cf03ce22fc2a199533726029ca7b99cf22165204afb5953a1c25bcc4ea91872eb25de449b8f330c720aa41559a5eaa7754ecca9935cb56b3da48c495350dc21b344ae9b93014e53dcd4499cf307e3dcc7bb84610c8e1144c23951329023e6c31c89372a753da68c495350dba53ca8c1c8030ffe460c7b49ab49f031d2c18c8f812a3a42948708183261a0ed4aa15535a99a69a2b1bd6372a6a48048125ab5b2ae54b6a9694e2a313462451a9b9303ce029cb579ab5351259fc88192dd307e4f6c791895d14713c8e79184613462141426a996d2ff93c8edc980a7299a53dc7919a893726029cd3694cd2cfe333c6488bd5270e50e480e95af341a53dc51c8d5724c6419cb655263b72669b40539103231228d40f396af356a6a24a66967f25ba498caa18a39307e02fcde795d31e7632446678bd5203a53dc9c394392b5e6834c468dab1b8237acad38e35260a4d9c6ab981128a650d4be48f332ef264fabe4c74b05f24f6cc1b812b2f9262346d5983f260a333cdc99a6d19226a245ea9387287259fc80e95af341a4d9cc08945303ce462451a95a71c6a50d4a6680a72d5e6ad462c8c47357a440cc1b85050a3246ec25e84bb2ba64f7451b9a2f2ef6064cabb92d521360cbc91257c9af924d74bbc92f71eca56b4d5c95771e3e426c9ee922529166cbcd60548ba60a4b74ae98f3b2b5a6ae4abb909b244a6b04a45925f2b364a74d0c4f1f9e76064478f939928a24f3a931ca3b1196498a9edd099114a4f6caa19262a3136234dc980a734da53dc88192dd307e079c4af9189286e5edc622967d1c6a5d2c1568f7b0a1614ac29691fd227a471c46f983c9ef70ab4a7b8f7b238e3df44389b86ae976e4cd3697b7188a59f471a83dd014e5334a7b895f2e964a4cc1f574b94763c8caa1974b379e4202bdbdb93014e60fca1b81e72d5e6ad4bdb907535126e4c0539a6d2cfe440c96e983f311a4624a1b98370292079cb579ab51e66498ca7a983f3726029cbdb895f34da079c28284d509b6550c05f974b14725ff4ad3925f0e9660eaa7ad1fd2a8602fcba595a724be467a931d4f71476260c237926329ea532a83aca3908a641d2b3ed83f372669b4b3f988d299a029ca7b967d1c92257cc9f9779231225ec95490e103ce5f8c4598a38afc76e1c79997e314726f3c3a5995732a26b0492f9090b70f0aa415682ab370e463491c925f2086148c2929645030559f6c1f967d116628e2b3eda893726029cd36967f22064b74b3e9189311a60fca6694f736c250dc8fe8d6f19222f5466796e512be079c9b196dd2472))) (q (ReplayFast.packedGroup 6 0x6e4c7798ef735b949a69349a89147949a69349a89264149a6dc99713147601a417b80a7218e5334b2a82e92a4a28e493494bd30de6edcc079add019e5fdac37db93147661bc1bc9836b76f6edc51b902b0b6251e497c84bd2fed5c4ea669b93014e5c4aa92db931de23bdc13a96fab0df28dcc3795249ed73dac23392d6b7936f2495450f1b79243c28d5dbc923555276de4949ca24f6f24893586fb79261ba7e7dbc91f9d4eb6de493acb40f6f24d0351dbb792476ad44dbc9351159c6de49670a5f36f2497c5593b792564ac1fdbc9307d4626de49188b75f6f24dd752d7b7924b5c51f5823b792608a985dbc926154586de49160a1636f24858570fb7925c3a9b7dbc926dd45d6de49174ad6b6f24b5a51e9b79247a2bebdbc92fad595ede49656b0c76f24c3150c7b792431aaccdbc92b314d3ede4934ea8ff6f24a3f52e5b7924b929f1dbc927c549c6de49270a4136f249045177b79245da8aedbc922b945c6de49170a97b6f24a5e54cdb7925332934dbc924d15316de494c4a23f6f2488f5649b792592290adbc924295f3ede497ceafe36f24bf8575bb7925d6a999dbc92666079cdc95333a64245849998a3712f64c84dc996c52fe25d54c1f93af29ee5a640e592dd147225743a59a4f2ef21e1c3c696572fd243c4ce793210e962574bf8897b21326c1498b98631f4645cc9429ac511dd673ece796392b8257c42d68fb91fa64742baad755264153dedc980a703ad4aa6be79b9f255257c2b62db930bde4c84c1f9754a66728e49909bc926665314d4496c4a6674c84de4933329ee3d9cb6354f7b726029ca7b897b25114cce9909bc926664ebcb249049303542fe0f390beafcb28f414e97e4a75f5d9cdc95321a64228d49d791df14714ebe9d79b79372628f49908a35379244f403485d7360a257c51d993f2422462405399752e261c6425d966f2376678c98d9006a4236e4c0f38a3926426f24d368a372422311485d8c912872530c65394193726029cc4c9b11283e49b4de49ac9199e3f3c9909a6914696b269909bc934da32446539b93146e029cc4c92111ade6b246ab9321146a6f2489e9a6d146e48446538d6f14764ebcdbc8deb1922175c4af8c45372636b4053845333c637048f2830517aa4104857953d2d1a64948f095d925d6426c82691051f9e6e64b5b8f3918b24b2c96e9509357a662cb5f989f33b25f44d95979f356e517485594631eda50328f2ca3d36f264fc8f25899946a175c62290bb2a7a6264b5b9b2333aa557a882d32134d228d2c9fca3b153264fa9d7c8cf327f28f49908a3512be6de42eb91e52ef264fa8f2db93014e4792dbcd32136f228d289ed321146a175c4af993f26426e4c51a895f0a12141426a913d0b2a655c51c5321b7924c849d79b93147a4eb4b2a8a392a3e2a6451d9b933792441451f5321a75e4c84dc98a3d00d20bdcc41925f03ea69b4da0803d33865c22990ca393726029c990934d23564b6a990ca390bde4c82da0ca3912ba6e4c51e93af368265cc17b94e9119e01a4803977f36821e1cd3a9b96a35725748d586d7243e45c29d7ca39147a4ebcbbd96af24ce28dcb2494c5372d499e51e93af2ef65abc51c895d24ce46ac8b886d72225499e51e9b93275e5abc51c9267279a648496e9b412ef21dfc3c38a3b360228f49d790c72d5e6db4dc95b01a19a00ecd80937908e2544c26a956ca4cf049c09590ccad5f6e4c7e7983f2d5e04ac866577b947a0a7415090c737265decc1f9266a75f029cdc95127a24e4ebcc01948d310e6aaaa46d127275e600ca468a34aadb0294ab6959ea0933dac7b39048a81b5034de49442a35f228c8d759c3b3863d2c51f52f9946e4be451f5b0585ee6e4a85fda6d33754b8ede492e2af6769b4bd9540da81a42face7c8cf112e0b9ad6ed6d7306d69b6d369b92a81b6f24a065a07b40e28fac37d86f147d6a264008a3eabe357c451f5671ace228faac9d593147d60fec1f8a3ea31327bc51f5bafb75e28fa985d30b147d42c68588a3ea083410451f549da93a28fa971d2e3147d4dbe9b78a3ea2eb45d451f5657900228fac31d863147d670ece18a3ea3b7476c51f5883b10628fab5bd6b7147d5666acc8a3ea5cb4b9451f53e3a7c628fa904d209147d45de8bb8a3ea2bb457451f54bd903228fa934c81b147d531633e8a3eac9319fc51f52158d0628fadccca05147d5d6e3408a3eb5f76f248b05709ae126bead03c9cd1436681ac37d0b130dd564e4628a3725ae27bc8ae871908c2564a8b8d171147d621ec439acb3725621e51c9bc9310e4ebcbad85e93731538e22494e2b73312dc9d79b99242a1124b245887b10e6f2451f94c5118a49a48b894bd1471621ede48a3f1026287493354c5a98a621c51b54c5b79228fc4098a1d29894be633d89ef25f16c0617b80a5007607d40349b00aa5b54b4a71931b2cad60fe50d9836a75b286451f4f4bb1063d2c9d654cd902628faa9ad0470ba6074aceccc9133b1564e51b88130976564ade4dbc91471401e0f39006b7936f24a9a8a35299a2574c1f918935126b74dc980a734da53dcce781e7349e6c144bd953331be1b74370941729e65204d089205335616b48df8fdaa40b1e34bbc90e1240a42643cf98452ba269c2902d0e10e96481491c925f2086569c0c190a520f96f26c1f874b299a25748c49a8935ba) (q (ReplayFast.packedGroup 5 0x75c82392dd130e232cde45acb946a6b2c99954bd94764eb4dc980a7297a4c841368a3d2a4a5954b5c9add2e2628e4c1f973924ca608c3c69170a97b28e4a5e90f137264eb4d368a35217e5fc4aa590a535121d2c05381e727c66e4c0f380a7217e5fc4d4491e903ae4b74beb980d0bae59c4870977112724cca9f1d3e32a8648a4b7954bda97a04b499954bda97a6e4c51c90bf2fe26a248ba9671014e60dc99d983f0e266ebc8f4921b0db646acca191612c025b24c228fcf10c258da8b0d3ad372609b405395252d724584d6e50bfa75a6e4cc06933304da42fcd658ef303ce029c51a983703ae54d409f92dd350228f4b2b9b93373e25ec7c59bc921c24f8cc2250bfa17e6bec51e50bfb7264ccc13682f7217e0c8414e822f2ad643c403483e72fca0b2cbe78feea17f6bec85f5655a75a6e4cb2a82a12dad42fedc993ad297a4ccc85f94e7290e09b4d3681e7372628f41f39b1f00d24c84cdd97a12e524334b2a50bfb72601a485f5487a90e6e4c03490bea90f6e4c11982f700d20f9ca439063218e4334904902722e2608ac06db93297a603499957e5afca6e4a7e7cfcf28fe4854bad99572b32538cbc75601b7263f3cbe7947f242a5d6ccab97d72fe24f8cb00884d2b3254b2d6edadd37254eb69d68a39299a3bb446299169ddb1e2451c54bda97a4ccab00db9312ba5802a5ed4bd146e1c647768ef1223e16dc97254bdb72652f451b84bb03ce1c649349a6d2312577c89393892232621c26d88c51de628d4c3d913f36764b8c9d995bd1ed6564c8168fe7203e017c9889b372f65577edc98a37014e49a4aef8a3b2e1e3bccd408a3d20926e4c51b92692e1e029cb585049a09242c48bb981b14714b8e2d58a36a97b4cccdc994bd03ce28dc97181390416585c9b78a372312681a971d4bd25c646bc51d9293297946be8d78fcf24e146bedc9809914720c14a5e826d235e53cc971926903ce28dc8c48ef3365a1d2c4b798632616664ca9a97d712725d944a09710a4e349c451b94bd25c65924a628a3922ba5a0c8a7515da4e252f49719b93147228dca629649013228ec1368305235e457451c878d229d45768ae873f3651453e8a78a38a4e352f451b918924e14b8e51a92e324d228dc8c497f1269d53ce7788eed146e53cc88fdb93223e6b72a5eca39297a6e4c990809903ce5ea477b92692d6a28da77bcef303a604fc77b8a3b2a3e136ca4e551fb7264c8451e80992a4a547abd4db9324d2079c51b96b503ad52f67e79b93264202640f38ef3297a074aa8fdb9300d2433480f951f019e5ea2a5ed3ad37264c8409f8a3d06f25bea77bdb93264228f41369b2c9de7) (ReplayFast.packedGroup 1 0x297a4ccc8ed8a38a6674ccc9d69b933596029c7799837027e0de4b7d5acbb7266b2cdc994bd147a029c0f3976703a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a40080000000008000a000000004000000084010000824000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a40080000000008000a000000004000000084010000824000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a40080000000008000a000000004000000084010000824000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 59, 76, 86, 91, 122, 157, 159, 175, 215, 226, 229, 231, 235] 0x8a40080000000008000a000000004000000084010000824000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
