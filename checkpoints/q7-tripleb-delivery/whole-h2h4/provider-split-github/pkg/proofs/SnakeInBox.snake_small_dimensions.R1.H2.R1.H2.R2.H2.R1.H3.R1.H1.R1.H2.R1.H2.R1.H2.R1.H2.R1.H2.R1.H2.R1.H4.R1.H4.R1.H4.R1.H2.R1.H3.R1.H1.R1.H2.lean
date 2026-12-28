import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x12263d272)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1aa1d42e855) (leaf 0x1de3ac738af))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ba3346284d)) (.fork (leaf 0x1021fc3b86f) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x152e9e28e)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1d61b43582b) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1b235464859)) (.fork (leaf 0x17a2744d88d) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x141852)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1021842e851) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e635469893)) (.fork (leaf 0x1a228448889) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1706d929e)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ce31c53867)) (.fork (leaf 0x16629451883) (leaf 0x109e0c264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x13e84c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1f63cc698b3))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x15a2444688b) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1616bb296)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe1bc35867) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x17e27c4d897) (leaf 0xfedf625e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x144858)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1f63cc5d87b))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ae27c4b817) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x188f0a2ac)) (leaf 0x1b633c668cb)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1d22a452889) (leaf 0x11462126a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 32 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 46 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 54 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 50 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(pinD h 43 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 61 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x129e4c276)) (leaf 0x1de2c45782f)) (.fork (leaf 0x1b21e42c855) (leaf 0x2023c4688b1))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1a233c6388f)) (.fork (leaf 0x18628c41803) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x15a6ad292)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xfa1b43582d) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x141e7c284)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0xe619c31843) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1aa25449815) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x153876)) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf21d42a835) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x15e2a4538a3) (leaf 0x10e615428)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1376674cc)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xba1542681d) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e2344668c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x14d86a)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1021c43786d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1d639c718c3)) (.fork (leaf 0x14227c4e899) (leaf 0x103e00260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x14c691520)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ce1dc33847) (leaf 0x7))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1b627c4e89b) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1ec3585b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1d62bc558a3) (leaf 0x11a62d26e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 5 (by decide)),(inc h 34 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 48 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 41 5 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 0 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 38 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 44 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x125e44274)) (leaf 0x17e2c4578a7)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de39c6786f))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x2022043c841) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x156ea6290)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1ba2f45089d) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x13ee764ea)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xd619431843) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x102139) (leaf 0x1e635c69893)) (.fork (leaf 0x16626c49883) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x176ee62a2)) (leaf 0x1181c5)) (.fork (leaf 0xfa1d439865) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x10c611266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x134e6227c)) (leaf 0x1822c4578a9)) (.fork (leaf 0xfa1742d855) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e2344678cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1646c1298)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde19c2782f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1308b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x14968b514)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xee1a433827) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee35c63897)) (.fork (leaf 0x1b22644a889) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x2b7)) (leaf 0x1d63346588b)) (.fork (leaf 0x1021e43a869) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x116e2626c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 33 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(inc h 47 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 40 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 56 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 37 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 51 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 43 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(start h 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x12de54278)) (leaf 0x1de2bc5382f)) (.fork (leaf 0x1b617c2d853) (leaf 0x1f63d479873))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x19e32c6384f)) (.fork (leaf 0x13623445883) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x15e6b5294)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ba3546689d)) (.fork (leaf 0x14227c4b81f) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x144e82286)) (leaf 0x1722d452895)) (.fork (leaf 0xea1b434865) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea35462895)) (.fork (leaf 0x1ae2644b893) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x15587a)) (leaf 0x1a232462889)) (.fork (leaf 0xf21dc39867) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x11161b268)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x13a66d280)) (leaf 0x1101b1)) (.fork (leaf 0x1be17c2d81f) (leaf 0x3e83f07c0f51e43905a074))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ae354698c3)) (.fork (leaf 0x12223c46889) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x14e8ec)) (leaf 0x1a631461883)) (.fork (leaf 0x1e61d439853) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1d239c71867)) (.fork (leaf 0x1c22844f891) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x14f69728c)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe21a432829) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1b627c4d893) (leaf 0xed5d33a4)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x19a32c4684d)) (.fork (leaf 0x1f61ec3585b) (leaf 0xb6565234))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17a2c4568a5) (leaf 0x11e635270)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 35 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 49 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 42 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 39 4 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 45 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x13a8c4)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac678af))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1da3746684d)) (.fork (leaf 0x1021fc3783f) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x148860)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x15222414809))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1ba2744d81d) (leaf 0xf25dd256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x13de744e6)) (leaf 0x1762dc598a3)) (.fork (leaf 0xe619c32863) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1b635c69893)) (.fork (leaf 0x16625449883) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1736df2a0)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1662ac51883) (leaf 0x10ae0e264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x133e6027c)) (leaf 0x1822c4578ad)) (.fork (leaf 0xc21742d855) (leaf 0x1e638c59873))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x19a2b44688b) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1626bd296)) (leaf 0x1822fc5789f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x107147) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1be27c4d81f) (leaf 0xffdf825e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x148689510)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xee1bc34867) (leaf 0x110a1f))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3646b897)) (.fork (leaf 0x1722644b889) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x18c7112ae)) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021e43b875) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1d638c6586b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11562326a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 33 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 40 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 55 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 37 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(inc h 50 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 43 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(inc h 62 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x12be50278)) (leaf 0x1de2bc5588f)) (.fork (leaf 0x10c159) (leaf 0x1ee3d4798b3))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de3446788f)) (.fork (leaf 0x15226444809) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x15ceb2294)) (leaf 0x1822f45d89d)) (.fork (leaf 0xfa1b43284d) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12e8ac))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x142e7e284)) (leaf 0x1ea2d459835)) (.fork (leaf 0xda1a432863) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1b235462895)) (.fork (leaf 0x1aa2d44e895) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x154878)) (leaf 0x19231c62889)) (.fork (leaf 0xea1942a835) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x110619268)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1386694d0)) (leaf 0x1e22c456891)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ea3cc5a875))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e234466891)) (.fork (leaf 0x13e23c4580f) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x168eca592)) (leaf 0x202304588a1)) (.fork (leaf 0x1021c436851) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1e639c718a3)) (.fork (leaf 0x14227c4e821) (leaf 0x105603262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x14d693524)) (leaf 0x1722dc54839)) (.fork (leaf 0xd219c32849) (leaf 0x6704e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1762744d88b) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba334658c5)) (.fork (leaf 0xf61cc3583b) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1d62bc5582b) (leaf 0x11c63126e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 35 3 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(up h 121 [122, 123, 89] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(inc h 49 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 41 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 38 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 52 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 44 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x13b8c6)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1b21842c855) (leaf 0x2023c4778d1))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x14622c41803) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1498e2)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfa1b435865) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f636c6585b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1428d4)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xe619431823) (leaf 0x112a23))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1e634c49853)) (.fork (leaf 0x1aa2644a893) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x152874)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xea1cc32835) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x10d613424)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x13666527e)) (leaf 0x1822c457831)) (.fork (leaf 0x1ba1742d84d) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e2344678c9)) (.fork (leaf 0x13e2444788b) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1656c3298)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x10116f) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x102dfe260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x14b68f28a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ce1bc33863) (leaf 0x2023c470881))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2bf)) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1762b45588b) (leaf 0x11862926c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 34 1 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 38 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 51 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 44 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(start h 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x12fe5827a)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ea3cc59873))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x19e31c4784f)) (.fork (leaf 0x19623c45883) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x14b866)) (leaf 0x1822f45689d)) (.fork (leaf 0xe21bc3584f) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1be2fc5089f) (leaf 0xfcdf225c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x145e84286)) (leaf 0x1722d44a835)) (.fork (leaf 0xda19422825) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x16e27c4b893) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x185703604)) (leaf 0x1d234464889)) (.fork (leaf 0xfe1dc39837) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1722a453889) (leaf 0x1358ba)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x13b66f280)) (leaf 0x16e2d459893)) (.fork (leaf 0x10915f) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1b6354698c3)) (.fork (leaf 0x14224446889) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x14f86e)) (leaf 0x1c631c61883)) (.fork (leaf 0x1e61cc31853) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ce38c63867)) (.fork (leaf 0x1822844e891) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x150e9a28c)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1d21a432829) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1b235c4c859)) (.fork (leaf 0x17627c4d81b) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ba3446684d)) (.fork (leaf 0x104a07) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1e23bc758af)) (.fork (leaf 0x1622b44682d) (leaf 0x139842)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 36 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 42 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 60 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 39 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 45 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x12363f272)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1aa15422815) (leaf 0x1fe3bc758cf))) (.fork (.fork (leaf 0x760d419813) (leaf 0x19a3144684d)) (.fork (leaf 0x1021fc3b83f) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x153ea028e)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12222408809))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1b23544c859)) (.fork (leaf 0x1ba2f44e89b) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x13d673282)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1b635c698c3)) (.fork (leaf 0x340580a012223846010) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1508f0)) (leaf 0x1aa324628c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15629c51883) (leaf 0x10a60d264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x13365f27c)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1f63cc59873))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x15a2744688b) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x161ebc296)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xde1ac3382f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1be2fc4f89b) (leaf 0xff5f725e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x147e88288)) (leaf 0x1722dc4b837)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13225c4a889) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1578fe)) (leaf 0x19e3346588b)) (.fork (leaf 0x106a0b) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1d22c454889) (leaf 0x114e2226a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 32 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(inc h 46 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 40 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 37 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 50 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(inc h 43 3 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x13c848)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1f63dc7a8f3))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1be3446788f)) (.fork (leaf 0x15224444809) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x15b6af292)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe21b43284d) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x14267d284)) (leaf 0x16a2cc52835)) (.fork (leaf 0xe61ac31843) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ba3646a895)) (.fork (leaf 0x1aa2744c895) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x17def42a6)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1d432835) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1111e9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1348b8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x137e684ce)) (leaf 0x1822c456891)) (.fork (leaf 0xfa1742681d) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c234466891)) (.fork (leaf 0x15e27c4788b) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1686c9590)) (leaf 0x118a2f)) (.fork (leaf 0x1021c437851) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1d639c71863)) (.fork (leaf 0x1822844f89d) (leaf 0x131832))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x14ce92522)) (leaf 0x1822e45b839)) (.fork (leaf 0xe21a433865) (leaf 0x5602c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1762744d893) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1a23346588d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1d62ec578ab) (leaf 0x11b62f26e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 48 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(inc h 41 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 58 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 38 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(prev h 52 5 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 44 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x126e46274)) (leaf 0x1de2c4578a7)) (.fork (leaf 0xc21642a849) (leaf 0x1fe3bc678af))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x20220430841) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x157ea8290)) (leaf 0x1762cc5583b)) (.fork (leaf 0xe21b43584d) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1b634c6585b)) (.fork (leaf 0x13a2544681d) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x13f6774ec)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1c61ac32863) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1776e72a2)) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1d439835) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e23a473869)) (.fork (leaf 0x16a2b4548a5) (leaf 0x10ce12422)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x13f84e)) (leaf 0x1622bc54831)) (.fork (leaf 0xfa1742d84d) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1a233c66851)) (.fork (leaf 0x19a2744680d) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x164ec2298)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1025fd260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x149e8c516)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ce1a433847) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1b22844c889) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2bb)) (leaf 0x1d633c658c3)) (.fork (leaf 0x1021e42c839) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1762b4558a3) (leaf 0x11762744c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 33 7 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 47 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 40 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 56 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 51 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 43 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(start h 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x13d8ca)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ea3cc698b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de33c6588f)) (.fork (leaf 0x13623c45883) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x15eeb6294)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x10a16d) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1be2844f88f) (leaf 0xfc5f125c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x145683286)) (leaf 0x1722d452835)) (.fork (leaf 0xda1a432825) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ae27c4c897) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x184f022aa)) (leaf 0x1d232462889)) (.fork (leaf 0xf21dc33837) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x15229c52889) (leaf 0x111e1c268)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x13ae6e280)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ae35469893)) (.fork (leaf 0x16224447889) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x16c6d129c)) (leaf 0x19631c61883)) (.fork (leaf 0x1e61dc39853) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1c22844e899) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x14fe9828c)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1d21e434865) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23646b899)) (.fork (leaf 0x1b627c4d88b) (leaf 0xeddd43a6)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1a23346288d)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x11b806))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1da2c4568a5) (leaf 0x11f637270)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 49 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(inc h 42 5 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 60 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 39 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 53 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 45 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x125643274)) (leaf 0x17e2c4578ab)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3bc738af))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x155ea4290)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1be36c6589b)) (.fork (leaf 0x1ba2844e895) (leaf 0x12c8a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x13e6754e8)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xce19431823) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e635c698c3)) (.fork (leaf 0x13625c49883) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x151872)) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xf21d439855) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2a4528a3) (leaf 0x133836)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x13466127c)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xc21742d81d) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1a233c668c9)) (.fork (leaf 0x19a2744888d) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x14c868)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1005f93f0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x148e8a512)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ce1bc34867) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ae34c63897)) (.fork (leaf 0x1422644a889) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x2b3)) (leaf 0x1d636c668cb)) (.fork (leaf 0x1021e43b859) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1762bc568ab) (leaf 0x13683c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 33 4 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 47 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 40 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 37 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 43 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(start h 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x12ce52278)) (leaf 0x1de2bc5388f)) (.fork (leaf 0xf617c2d853) (leaf 0x1f63d4798d3))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1de33c658c7)) (.fork (leaf 0x1922a444809) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x15d6b3564)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xda1942682d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1c23746689d)) (.fork (leaf 0x14227c4b88f) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x143856)) (leaf 0x17a2e45a895)) (.fork (leaf 0xd219431825) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3646a895)) (.fork (leaf 0x13e2644b893) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1816fb2a8)) (leaf 0x1b232463889)) (.fork (leaf 0x1ea1d432835) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x110e1a268)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1408d0)) (leaf 0x1e22c456831)) (.fork (leaf 0xbe16c2781f) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1a233448851)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1696cb594)) (leaf 0x18e31461883)) (.fork (leaf 0xee1d439863) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1c22844f899) (leaf 0x105e04406))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1468dc)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1d21a433865) (leaf 0x72064))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1c23646b899)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x19a32c6284d)) (.fork (leaf 0x1f61ec3985b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1388c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 35 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(prev h 49 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 59 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 52 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x128e4a276)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1b21642a849) (leaf 0x2023c4768b1))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be344678c7)) (.fork (leaf 0x14624c41803) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x159eac292)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xda1ac3282d) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x14167b284)) (leaf 0x1e62cc49833)) (.fork (leaf 0xd619c31843) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea35469895)) (.fork (leaf 0x1aa2744a893) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x17a6ed2a4)) (leaf 0x1ae32463847)) (.fork (leaf 0xea1cc2a835) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1d239c64869)) (.fork (leaf 0x1131a5) (leaf 0x10de14426)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x136e664ca)) (leaf 0x1622bc48831)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1a233c48851)) (.fork (leaf 0x19e2444788b) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x165ec4298)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x108a0f) (leaf 0xba15426845))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1035ff260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14be9051e)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xce18c23827) (leaf 0x5))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13e2744d88b) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1ec3585b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1d62b45588b) (leaf 0x13783e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 34 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 48 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 41 4 (by decide))⟩,(up h 89 [73, 121, 25] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 57 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(prev h 38 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 51 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 44 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x130e5a27a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee3cc718b3))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be33c4784f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x160eba296)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe21bc3384f) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1be2844f81f) (leaf 0x12f82e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x146685286)) (leaf 0x17a2d452895)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1f63cc7587b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1568fc)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1622a452889) (leaf 0x113e2026a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x13be70280)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1021842f851) (leaf 0x1f23dc6b8b7))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1b635469893)) (.fork (leaf 0x1a224446889) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x16f6d729e)) (leaf 0x1c632c61883)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1de39c63867)) (.fork (leaf 0x14227448821) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1478de)) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1d61b435863) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1c23646a899)) (.fork (leaf 0x17a2744d895) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3446684d)) (.fork (leaf 0x1021fc3d86f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17a2b45282d) (leaf 0x12163b272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 36 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 50 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 42 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 39 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 54 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x122e3e272)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x1aa1742a815) (leaf 0x1de3ac7386f))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1da3346288d)) (.fork (leaf 0x1021fc3b85f) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x15369f28e)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1d61bc35863) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f23646a899)) (.fork (leaf 0x1ba2744d88d) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1418d2)) (leaf 0x1762d459833)) (.fork (leaf 0x1021842c821) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e635469853)) (.fork (leaf 0x1a22c448889) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x150870)) (leaf 0x19a324628c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1c629451883) (leaf 0x109e0c416)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x132e5e27c)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1f63cc69873))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x19a2444688b) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1616bb574)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde1ac3384f) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1be27c4d88f) (leaf 0xfedf63ea))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1448d8)) (leaf 0x1722dc598a7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x15787e)) (leaf 0x1d633c668cb)) (.fork (leaf 0x104177) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1722c454889) (leaf 0x114621440)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 32 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 46 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 37 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 50 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x12a64d276)) (leaf 0x17e2bc558a7)) (.fork (leaf 0x1b21642a819) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1a233c6384f)) (.fork (leaf 0x13224444809) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x15aeae292)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xda1ac2682d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x141e7c4f6)) (leaf 0x17a2d459835)) (.fork (leaf 0xe619c31823) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x16a2744c895) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1538f6)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1d432855) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1101e9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x134838)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x137e6827e)) (leaf 0x1622b454831)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1fa3d479875))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1a233464851)) (.fork (leaf 0x19e2bc4888f) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1686c929a)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1021c437869) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1d639c718a3)) (.fork (leaf 0x14227c4e891) (leaf 0x103e003fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x14ce9228a)) (leaf 0x1822e45b899)) (.fork (leaf 0x1ce1dc33827) (leaf 0x87))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13e2744d81b) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1a2334658c5)) (.fork (leaf 0xfe1ec3583b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1762bc5588b) (leaf 0x11ae2e26e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 34 7 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 48 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(prev h 41 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 3 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 38 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(up h 122 [121, 126, 58] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(inc h 52 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 44 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x126645274)) (leaf 0x1622bc5388f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1de39c5786f))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x20220438861) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1576a7290)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe21b435865) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x17a2844e81d) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x13f677282)) (leaf 0x16e2cc51833)) (.fork (leaf 0xd619431823) (leaf 0x1ee39c6b877))) (.fork (.fork (leaf 0x10b139) (leaf 0x1e635c69853)) (.fork (leaf 0x1a62cc49883) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x176ee65ca)) (leaf 0x1ae324638c3)) (.fork (leaf 0xfa1d439855) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15a29451825) (leaf 0x10ce12266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x134e624c2)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xba16c2a81d) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1a233c66891)) (.fork (leaf 0x15a2744680d) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1646c1580)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x101dfc260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x149e8c288)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ce1dc34867) (leaf 0x2023fc70881))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1722844c889) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2b9)) (leaf 0x1d63346584b)) (.fork (leaf 0x1021e434839) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1d632c5586b)) (.fork (leaf 0x15e2b45582b) (leaf 0x11762726c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 33 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 47 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 40 7 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 56 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 37 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 51 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 43 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(start h 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x13d84a)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xb614c2581b) (leaf 0x1ea3cc71873))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be33c6588f)) (.fork (leaf 0x19623445883) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x15e6b5568)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10716d) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ba3546685d)) (.fork (leaf 0x17e2844f88f) (leaf 0xfbdf03de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x144e82502)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xda1a432845) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea35462855)) (.fork (leaf 0x16e27c4c897) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1558fa)) (leaf 0x1b232462889)) (.fork (leaf 0xf21dc39837) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ce2bc53827) (leaf 0x11161b434)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x13a66d4d8)) (leaf 0x1121b1)) (.fork (leaf 0xfe17c2781f) (leaf 0x1141f5))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x14224447889) (leaf 0xd55a3344)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x16bed029c)) (leaf 0x1c631461883)) (.fork (leaf 0x1e61dc39863) (leaf 0x20238440861))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1822844e899) (leaf 0x106e0640a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x14f69752c)) (leaf 0x1722d454839)) (.fork (leaf 0x1d21c434865) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1b235c64859)) (.fork (leaf 0x17627c4d88b) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1da344668c5)) (.fork (leaf 0x1f61ec3583b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1da3345686d)) (.fork (leaf 0x1622b45288d) (leaf 0x11ee36270)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 49 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(prev h 42 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 39 4 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(bitC h 57 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 53 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 45 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x124e42274)) (leaf 0x1622bc558a7)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3bc738cf))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3344684d)) (.fork (leaf 0x1021fc2f83f) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1488e0)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1d61ac3182b) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63746d85b)) (.fork (leaf 0x17a2844e895) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x13e675282)) (leaf 0x1762dc59893)) (.fork (leaf 0xce19431843) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1b635c69853)) (.fork (leaf 0x1a625449883) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x173ee02a0)) (leaf 0x1aa33462845)) (.fork (leaf 0xf21d439865) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x10ae0e41a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x133e604be)) (leaf 0x1622bc56891)) (.fork (leaf 0xc21742d84d) (leaf 0x1e634c59873))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x15a2744888d) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1626bd578)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1ac2782f) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x10c147) (leaf 0x1be36c4f85f)) (.fork (leaf 0x13e25c4781f) (leaf 0xffdf83ee))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x148e8a288)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xde1a433827) (leaf 0x2023f47d8f5))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1be35c698c7)) (.fork (leaf 0x1b22644b889) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x18ff1862e)) (leaf 0x1d6334658c3)) (.fork (leaf 0x1021e43b869) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1d638c5586b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x115623444)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 33 3 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 40 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 55 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 37 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(prev h 50 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 43 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 63 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x12c651278)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xbe1742d81b) (leaf 0x1f63d4798e3))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1a233c4784f)) (.fork (leaf 0x19226444809) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x15d6b3294)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1b43282d) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1c23746a89d)) (.fork (leaf 0x14227c4d897) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x142e7e4fa)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xd219431845) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1b235462855)) (.fork (leaf 0x1aa2744a815) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1548f8)) (leaf 0x1a232463889)) (.fork (leaf 0x1ea1d432855) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16e2bc538a3) (leaf 0x110619430)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x140850)) (leaf 0x1622b448831)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e234466851)) (.fork (leaf 0x19e2bc4788b) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1696cb29a)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1822844f899) (leaf 0x105e04262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x14685c)) (leaf 0x1f22e45b899)) (.fork (leaf 0xd219c32829) (leaf 0x6a054))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1b62744d88b) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x19a32c6288d)) (.fork (leaf 0xf61cc2d83b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1d62ec558a3) (leaf 0x138840)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 35 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(inc h 49 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 41 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 52 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x128649276)) (leaf 0x1de2fc588af)) (.fork (leaf 0xf21642a849) (leaf 0x2023c4778b1))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1a233c6588f)) (.fork (leaf 0x18622c41803) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1596ab292)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xda1ac3284d) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x140e7a284)) (leaf 0x1e62ec59893)) (.fork (leaf 0xe61ac33863) (leaf 0x2023e47b8b9))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ba35469895)) (.fork (leaf 0x16a2744a893) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1528f4)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ea1d439865) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f23a473869)) (.fork (leaf 0x10f1a5) (leaf 0x10de14266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x136e6627e)) (leaf 0x1e22c457891)) (.fork (leaf 0xfa1742d81d) (leaf 0x1f23d4798d5))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1a233c64851)) (.fork (leaf 0x15e2444788b) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1656c3584)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x10716f) (leaf 0x20230440841))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023846c8d1)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x102dfe3fa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x14be9028a)) (leaf 0x1722dc5a899)) (.fork (leaf 0xee19c31847) (leaf 0x20238460881))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13e2744d893) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x63e)) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1ec3983b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1d62ec568ab) (leaf 0x118e2a26c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(inc h 34 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 48 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 41 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 38 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 51 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 44 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(finish h)⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x13065927a)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1f63dc79873))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de37c6784f)) (.fork (leaf 0x15626c45883) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1606b9296)) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21bc3582f) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x17e2844f81f) (leaf 0xfcdf23e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x145e84506)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ae27c4b893) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x15687c)) (leaf 0x1d236464889)) (.fork (leaf 0xee1cc33837) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1d22a453889) (leaf 0x11361f26a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x13b66f4dc)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x10aa13) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x16224446889) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x14f8ee)) (leaf 0x1a632c61883)) (.fork (leaf 0x1e61cc29833) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de39c638a7)) (.fork (leaf 0x1c22844e891) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x14785e)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1d61bc3686b) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1422744d895) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3446688d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1e23bc738af)) (.fork (leaf 0x1da2c45682d) (leaf 0x1398c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 36 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 50 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(prev h 42 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 39 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x13a844)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3bc758af))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1da3746688d)) (.fork (leaf 0x1021fc3785f) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1546a128e)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1be3746d85b)) (.fork (leaf 0x17a2744d81d) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x13de74282)) (leaf 0x1e62d459893)) (.fork (leaf 0xd619c32863) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x12e25449883) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x172ede2a0)) (leaf 0x1aa334628c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16629c51883) (leaf 0x10a60d418)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x13365f4bc)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1e638c69873))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x19a2744688b) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x161ebc576)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x104147) (leaf 0x1be36c6789f)) (.fork (leaf 0x17e27c4d81f) (leaf 0xff5f73ec))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x148689288)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1f63ac5d87b))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1422644b889) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x18bf102ae)) (leaf 0x19e3346584b)) (.fork (leaf 0x108177) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1d22e454889) (leaf 0x114e22442)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 33 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 46 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 40 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 55 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 37 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 50 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 43 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 62 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x13c8c8)) (leaf 0x15e2ac5382f)) (.fork (leaf 0x102159) (leaf 0x1ee3d4798e3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1be3446784f)) (.fork (leaf 0x19224444809) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x14a8e4)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe21b43282d) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ba36c6685d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12e82c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x14267d4f8)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xe61ac31823) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1aa2d44c895) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x17e6f52a6)) (leaf 0x1ce35c63847)) (.fork (leaf 0xfa1d42a835) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x10fe18268)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x13866927e)) (leaf 0x1822c456831)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c234466851)) (.fork (leaf 0x19e27c4788b) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x168eca29a)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1021c437831) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1c22844f89d) (leaf 0x1318b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x14d69328a)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xf21a433865) (leaf 0x5b036))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1b62744d893) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1a23346584d)) (.fork (leaf 0xf61cc3585b) (leaf 0x11a804))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1d62bc5588b) (leaf 0x11be3026e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(up h 121 [122, 123, 113] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(prev h 41 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 58 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 38 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 52 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 44 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x13b846)) (leaf 0x1622bc5382f)) (.fork (leaf 0xc21642a819) (leaf 0x114a27))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x12622c41803) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x149862)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe21b43582d) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f636c6985b)) (.fork (leaf 0x17a2744a81d) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x142854)) (leaf 0x1e62dc59833)) (.fork (leaf 0xe619431843) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1e636c69893)) (.fork (leaf 0x13a2644a893) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1776e75cc)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea1cc32855) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a2a452825) (leaf 0x10d613266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03803405004) (leaf 0x13f8ce)) (leaf 0x1822c457891)) (.fork (leaf 0xba16c2681d) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1c2344678c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x164ec2582)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x820fc1e83b))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1025fd3f8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1458da)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ce1a433827) (leaf 0x2023e470881))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1b22e44c889) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2bd)) (leaf 0x1d636c678cb)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1d62b4558a3) (leaf 0x117e2826c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(conC h 9 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 56 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 2, 14, 22, 38, 70] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 51 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(start h 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x12f65727a)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3cc69873))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be33c6384f)) (.fork (leaf 0x15623c45883) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x15eeb656a)) (leaf 0x1822f45a89d)) (.fork (leaf 0xe21bc35867) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3746689d)) (.fork (leaf 0x14227c4781f) (leaf 0xfc5f13e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x145683504)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xea1a432825) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1857032aa)) (leaf 0x1b234464889)) (.fork (leaf 0xfe1dc39867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1622a453889) (leaf 0x111e1c436)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x13ae6e4da)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x10115f) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ae35469853)) (.fork (leaf 0x1a224447889) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x16ced229c)) (leaf 0x1a631c61883)) (.fork (leaf 0x1e61ec39853) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1422744c821) (leaf 0x10760740c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x15069928c)) (leaf 0x1722d44c839)) (.fork (leaf 0x1d21a432849) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23646b859)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1da374688cd)) (.fork (leaf 0x102a03) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1622b45282d) (leaf 0x11fe38270)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 36 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 49 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(prev h 42 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 60 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 39 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 53 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 45 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x125643484)) (leaf 0x1622bc5588f)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1de39c678af))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2022043e841) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1566a5290)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1d61ac2582b) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1be36c6585b)) (.fork (leaf 0x1422744681d) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x13ee76282)) (leaf 0x1762dc59833)) (.fork (leaf 0xe61ac32863) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ae34c61853)) (.fork (leaf 0x16625c49883) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1518f2)) (leaf 0x10f1c5)) (.fork (leaf 0xf21d439835) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1338b6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1346614c0)) (leaf 0x1622bc56831)) (.fork (leaf 0xba16c2a84d) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1c2344678cd)) (.fork (leaf 0x19a2b44888d) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x14c8e8)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfe1bc3384f) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1be27c4781f) (leaf 0x130830))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x14968b288)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xee1a433847) (leaf 0x2023fc7d8bf))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1be35c63897)) (.fork (leaf 0x1722644a889) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x2b5)) (leaf 0x1b63346588b)) (.fork (leaf 0x1021e43b839) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1368bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 33 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 47 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 40 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 105 [107, 97, 41] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 56 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 37 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 43 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(start h 2 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x12d653278)) (leaf 0x15e29c4782f)) (.fork (leaf 0xbe16c2981b) (leaf 0x1f63d4798b3))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x19e32c6388f)) (.fork (leaf 0x11e23445883) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x15deb4294)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1b42682d) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17e2844f897) (leaf 0xfb5ef3dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x144681286)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xca18c22825) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3646a855)) (.fork (leaf 0x16e2644b893) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x181efc2a8)) (leaf 0x1d232463889)) (.fork (leaf 0x1ea1d42a835) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x110e1a432)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x139e6c280)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15e27c4780f) (leaf 0xd4da2342)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x14e86c)) (leaf 0x19631461883)) (.fork (leaf 0xee1d439853) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1d239c718c7)) (.fork (leaf 0x1822844f891) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x14ee9628c)) (leaf 0x1822e45a899)) (.fork (leaf 0xe21a432849) (leaf 0x79072))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1c23646b859)) (.fork (leaf 0x17627c4d893) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba3346584d)) (.fork (leaf 0xf61ac2d83b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17a2b45582d) (leaf 0x11de34270)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 35 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(inc h 49 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 42 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(inc h 59 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 39 3 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 45 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x12964b276)) (leaf 0x1622bc4782f)) (.fork (leaf 0xf21642a819) (leaf 0x2023c4748b1))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1de344678c7)) (.fork (leaf 0x18624c41803) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x159eac556)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xfa1b43584d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x14167b4f4)) (leaf 0x1722d459835)) (.fork (leaf 0xd619c31823) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x17aeee2a4)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21d432835) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1d239c54869)) (.fork (leaf 0x1171a5) (leaf 0x10e615266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x13766727e)) (leaf 0x1e22c457831)) (.fork (leaf 0xfa1742a84d) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1c2344668c9)) (.fork (leaf 0x15e27c4888f) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x165ec4586)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x10a16f) (leaf 0xda19426845))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1035ff3fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x14c69128a)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ce19c31847) (leaf 0x85))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x17627c4e89b) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1762bc558a3) (leaf 0x1378be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 34 5 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 48 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 41 4 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(inc h 57 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 38 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 51 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 44 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x13165b27a)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63cc71873))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x13a2444688b) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x160eba572)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21bc2782f) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e26c4b88f) (leaf 0xfe5f525e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x146685508)) (leaf 0x1ea2d452835)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1887092ac)) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1722a452889) (leaf 0x113e2043e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x13be704de)) (leaf 0x1762d459893)) (.fork (leaf 0x1021842e859) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e6354698c3)) (.fork (leaf 0x16228448889) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x16fed829e)) (leaf 0x1c634c61883)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1de39c53867)) (.fork (leaf 0x14e29451883) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x15269d28e)) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1d61b43584b) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ba2744d895) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da374668c5)) (.fork (leaf 0x1021fc3d85f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x121e3c272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 36 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 50 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(prev h 42 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 61 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 39 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 54 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 46 3 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaf2190c987141d0c7667684bd098a019c27481a286372b4c0b68ad88633339c64488c8862f0b2410382b8862b1eb441c431383f20af2188c9a315a50c3e15e8d53056d0c3656d8dc115b10c2e6428a7315a50c265218dbf148d0c1e5b38b6903410c165298a4d034d0c0e67489dd17fe28fa180c3e115a6321217fcb3b168633ea17dcae305f50bf61f483eb033d0b2e1658abf05f72b9c0d342f98f5a2da43c542e99086368c41e42df94e229d40d042d588e22b8c56e42d3948a33a2165cceb157605c455f42c187be0f6c0cf42a786d60922151c3bd0786068a14fd1cb23b508961129004853708948014299844a400214bc2251ffd0a4e1128ffc83a3074478b429183a23c52147c1d11e250a360e88f108507074478741d383a63c22140c1d31e0d09fe0e98f0484df074c781426b83a63c020f0c1e11dcd09a60f08ee484cf0784771426583c23b82131c1e11dbd09860058ed684bf087c742425d843e3a0a12dc21f1d01096610f8e7e84ab032472f4215842a393a129c2151c99085e10b8e408443085c71f41e39c6208840f18e2284a3088470f424f990a09364d28b828493113c21e42319086363c420422f8ede1dc467d4229a02e269c80c42259ff200047fd421991ae236446d88dd034e29945348cfa84031ec446541f596d62db40d041e59cae396404fc6ab013e33aa0f0cedb035e3b720e9cefd0f663bfa0c5cf191e36062c67241d19e160704786410d9d923b1c6968e9e81970434759400b80163b0c75981cf0016079c10f8ec3019639d47428e970016087c0648ec301963b147558ead1d3e3a4c74182251ce1073e7448d291d15032e7598e671a3a39a2005c2290196087c74381e71cf2086473282151caa074c0e881e103ca07d40e7800b23b2475c6f2400b801637ca0e7c1cf1c0107d60fa8e0a83cb079470c41e183c238a20e8c1d11c71074e1008e468197087c0f380c9042a085c74d8e9d1d163a1473a8e771cd239847278e41045e078c0e98e211c46387470880cb1c1d08be718873f1c5908a610f81e701923abc7588e9f04463a5c7428e77044b397c72b8d171cb1088e74f8e891a463a2a110c2211c1a06ac707422183a6384210fce7b036239f20f3c0c90432398a064c21f0442079c0f181d31c6638d47168e211c46387470880c91c1d088610b8e42843f085472842198432085c1008e448433085472942179c76000c71e42159c9206b4725420183a2079c71b41d183c2074471341e183ca078470b41e583ea079470441f583ea08048eb91d51bc508060058df083eb073c6ff41e783a2078c71241d183c2074470a41e183ca078470341e583ca079c8ea91d31bc1079e0058dee83cb073c6fe41e383a2074c70941d183c2074470241e183c2078c8e991d11bbd078e0058dec83c3073c6fd41d383a2380c0e981e1239e47346ed41e1801637a20e9c1cf1bed07460e881d323a2473c6ee41d3801637aa0e8cdf9039f33846fa400b99ba379a004c0091b06002a0e6c0091b02002a0e5c0091afe002a0e4c0091afa002a0e3c0091ae6002a003c0091ab6002a002c0051a16001a0e0c0051a12001a0d8c0051a0e001a001c0051a0a001a000c0011a06000a0d7c0011a02000a0d6c00119fe000a0d5c00119fa000a0d3cce319be33da0d1cce119ba33d20d0ccdf19c633ca0cfccdd19c233c20cccc9f0015065e60f800a832726ec003417d9372001a0bac9b7000d05ce4da800682e326cc003416f935e001a0b6c9ad000d05ae4d5800682d326a4003416792fe000a0b2c97d0005058e4bb800282c325d400141578f8e001a0a9c7c5000d053e3e18006829b1f04003414b8f7a001a0a4c7bb000d04de3dc800682631edc003412f8f12000a096c787000504ae36b800682531b5400341278da6001a092c6cf000d048e366800682431b2c003411f8d92001a08cc6c7000d0456362800682271a4c00141058d22000a081c68f00050406344800281ff1a0c00340fd8d02001a079c67f000d03a633e800681cb19ec00340e18cf2001a06dc677000d035e33a800681ab19cc00340d38ce2001a068c63b0005033e31c8002819b18dc00140cb8c62000a064c62f0005031e003862d00090316003862b0009030e0038629000903060038627000902fe0038625000902f60038623000902ee0018621000102e6001861f000102de001861d000102d6001861b000102ce0018619000102c60018617000102be0048613001502b63058008814f174400440a58ac60022051c35d000902861ad800481270d64002408d86ae0012044c3530009021e1a78004810b0c74000408386360002040c319000101fe18b800080fb0c54000407b8626000203cc30b001101de184800880eb05d4002407382e60012035c1710009019e0b7800480bf05b4002405d82ce001202bc1310001015606b800480a70354002404b81a60012020c0d1000900fe06780048077033400240378192001201ac0c7000900ce044800080630204002402f80fe0012016c07d000900ae03d8004805301e40024027806a0002012c0310001008e002802d000d0086002802b000d007e0028029000d00760028027000d006e0028025000d00660028023000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x12122e0c1ad011500e60d5803886bf00141af44c5898a33b225dc4bb19d913062608cec897f12fc67644c3898633b22dec1c102ed15ae0e4856a837b06f467241b7836e33920d9c1b319c906e60dc8ce4837706ec6724585835e1e2a1d8c3b119d10ee60e68ccc875f0ee46744267875e33a212dc00919a1085e0d68694839f0024306405180a23392071c26701c63b4476387691d91038e2c2825b1d66073c12d8eb30b0a038c10b8ea51d1a096429481e504a608842a082511c36343470e41cf9d3e3a8c0e7821681c73a240718e8a8b6b07e417682be86f3430421c90c2836b06d4672437186e20de40cf430b990e223426740f5867e0c2a078c0f501e2067a22ec45d164210fa2d7c9a506151686249819e8b3b00242f1860c8b372bf45818cfa8b2b30042c7cbdd1b8a2f522a0c5411c5d096e12d8eba871b0e348cf4587871a46722c2c25b1d7907960f28e5a8a5314a4735458381f208142924581847234dc11e453d8a9e14f467c457fa2f2300c8bd4075828601d411d43c5a0d60f148364525835a0f7c292457d9f46237c7d24579a1822ba4861457590ba07bc0d38005034515be7ef82f11fb915b67d88fb31f463e947cb8d551f1d15a68358a5520d9159e4648ce68acb10ec69084448ac70bf42c44515860a14540d3456181ee17ac15f455f82ba252c673455d99da31946348ceb065e12f22adcc09093e2f522accced065e16a425e455795ca2b8467d455598a629cc67545538892119c222454d83120b1c15d454999ce1afc18c441d8a9605fc28842f185e2257c67343b5859a0ad2130c6bf0ea509763d8883884ab062415a4223883a2ba4675421f8cda19bc0f3c3b519d107863f587ed0341074e0d5863c83a31f9c3f081a08197339c3d488d91199032683583d520d9002e2a4854d03a2074c10a8efb03c2097412a800b0192079c10f8ed71d8e3b64744822301963a2c76486fb1cb1032e72f8e7701963a2c764872b1cd1032e7428e711d063a6475580cb1d7d095612a8e9304c20434753425d84c2043412e8eab1d82002c76c454d83163c922a4cf391e5109a60c58f22842b09a42a4825b1d82085412e8eac8a933b5412d8ebb1d663b4c7648d2f1d8d096e10a8ea91d4e088c10bc1e31d1d08560f182551d29078e12d85490a9a085410b854103c515360f28e5c8a9314a473645419c5a19bc71540079fd6001c7f6453fa04a0014813453ba06614ec8198377206914ee67489c7206914de87d8b5521f914d68b78bed22e10e36676838c8a6746ec0e691bc84bf470c00491c484bb095474c825f0a52079c73a425584ba14cc0f282548a6714a4738453199da121c18e45299cce1b0473440598caa337402c4525812a022a291c647141d147e62a8c57152a0d7228bc1b1034514564c48a168a1b2cbc5948cfa89ff236c46c830489eb00041b48327063d13ce5ee8dc717ad138e8a684f3229d138636d86dd0341137e6748c09062a137c4d084dc89bf127c51f44dd862a068226dc9d713ba10f207fc83d026203fc0d344d999d613646e78ac089b32ae467544d783e233e2098c839026220f2268c1ef0365133e6268dcf18a909b61368ce689972f5c6d68bde899332145af8c4c89731d5c08c84b78ec6069a259c0f708da10fa0fec1fb03fa067a257cd19047512ae139813f0479127e4ea89db03411276676851d092212f224dcced0916125625f848389d213ac0d144818a2e148467c447f94c629b40d341198eae04643a9447d957633aa23dc597091e16221a4cadd06922b4a23cc275034511de5808b05034d11d642b8cfa88e708dc68a823a88e305041a5446f99da13ac0a084c288d306e469f81b280bb01740d14343952e0d0a230c7ad0341117e3708b1e871b46648cd838d18ce33aa01ec03d19c911664208d8b107d10e657c8af3034d10de5c88b9719f510d61ab8c4c88672d8c5b081a087670ecc67444319eaa3daa214cfa304f23e92213c6b3119d109656e8d9915ad10865618cea868f26946078346883f2b746cd8ada8827339c4ab86b9112a0e12207c9a306b90d1634b8344880f167c11d440589ea33e2200c7ad17050f9652f83e487ff460c0e4918487e7353c15a434982420d221f8c2eb06b10fbe4d18b8287cf45348a78b9d173e069a1f2c76716b90e6e4d28c8507350f8e0d3898915850f665a2830c87af31446dc8c56877710fc6b6843a876f424c85443ada212071c88543a9a34a0ea21d5c8d319cd072e0e591ae8753072c8d64395872a33aa1d1c3a30eb10e9e15b8d4b05650e8e6c5875a86630cc467643a1946a28a45084385870a339a1cfc6db0d290e6e1ab8ad2870732441c14395881a3584207439197b637645ec438fa29a13b48a7438da33216ac8cd438b941e370c506438995ea33ea0e5d1a9039646aa1c3c89b113206821c2cc8707071ec4464435795220d5a1c0ccad19a10dfe3a98d9d0ea90d9e09581a686bb225444881a086b72d7c127435984260aca1abca8d03410d5667388d31b6e232a1a9c20705690d465278a5119f50d3e38f8d9d0e3904a609481a6869b31dc6408cfa869713046b084c28693064c0d3434799d229046e18a3e85970b2c6754345952e2254373869486872a540d0434199d20cdc6b183b2867317bc60085f516be2f7219bc3b719d10cd62368ce8828f051c676433385e6)) (q (ReplayFast.packedGroup 6 0x11046b3843c8d9b1b346de8ce90cc6302416946cf942236ec50946cd99d2198c60485c48d971a7c10b43478cda0d1a094c6bf15b20c6c09487588d93236c2f946c5969e1b12363c2fb034e265c56e46c58d7e19b43a946c381da114c2204643856634fc15c41d38c86074a117c65f01c203cc07e883d14222fe46038be7045d1ac667387a511b217ea357c157029217ea356c75d1b321d5a074ca0f01d2285a1f1cceb05960bec35383e28d5719343b187248d430bec0d389890ba51a663b086b50eb11a5e28e841c8d2b1aec10b45398a721442349c7e9076a3392162c2c505c60ae2348cce70f621afc64885668b5b16b4676468f8ec21a8c39146778cee339a073c0e701d6067a346c1a10d06074a345c7a90bf51a26109861a8d0f2fdc5f18bde836f33940db8d3303791a1632381d28d071f8c3ef81a0830b06140cf468185d60afa33fc5d70b8a05ac07f467d891a122c0cf467b8fca30245ea4679834e0c144cc85c68cef1acc46d8675875636942f9461b81da186a2d0c4910b4119ce6438ce68ce333b40a2852d065e15646ba84ba828305040dd4669929a339a32ec3290b9d05660ac85c28cb7128c250819e8caf339429681450ca706cc69e81b48ca3075c0ed81a28c9f026c204464b893219262cb85888c370bac166817b057d16ae2d58cec8373339402681db0371185e377821688c7118c5998cea82cf0dec1be819e82cb026c675416182c205945c1416382ce058c5c14613a25644f214bd11d21e20a5a308d0c721b5183e84e90b68c1b4274858460ba0e2421a2fcc00720b515d6822905a8a7741148304293852614ea2b7cfa91f7914ce2998f928aab3df47c9453f9efa3e62141c2831ed5062e0c58f468a6b3cb47a3426f9e5a3d02129c2290ade41ca114c0070a7e4172003c22904a609bc003900e845308a482342538a6a094c3098fd48a6b14d43088fbe8a6b14d43078faa8a6b14cc3068f948a6714cc3058f7e8a670a0c2aa8f6c850709ac1418f5684d7062c1358f428317098c0c58f2e87cb2cb40e383e487ff21540f48574873f2a4434d81ad110e1aec1cf4345835a1abc1a241f78bf207da0f1c1e30c3508860f18eb7044214d4767426383c6098c2998eb8871b0ffc1c645418a82185a322d14922bd19068a5915c8c7b45248ae463ba24a44d231cd0e7053518de85e90d48c6b42fc8694633a17a434a318d093215518be833907c8c5b41a483e462ba0d241fa314c28f20a108967e482248c4f3f2c11246259f423ed2311cf9f1f6918867d08fb68c3f3dd47c4400b80163d8a30ec00b1ec1186e75b826283c7186c0f18e908c373a34752425fa366097a148d1b104bd0a068d991b684d346c48db40e381c63d2a128c0e31e91002e071800b1e9908561288f3081c7186c13482910502038c10a8ef88c37094479b461984a23cca12fd1b504bd072e8d381ca871b465c1c64617a32a0e322c3d1930b0d18568c8858687ff45b41ff4541a2d60ffa29bd1670a8114a68b18528853743e414d4299a1ee0a621d6d0f5075a14dc88143ad875a44422b7d0590a7f08a4821428fa02a0a3a146d013051909fe808827e8a7740341374229800e14ec29f900b0452406a29fc53f205114ee29d9036844b3f6c11242659fb2099212ccfd704b10a4e7e98252800f184c14980071fa215bc7f04007800e3fba309cfbb0c233e9c307cf910c1b3dec305cf690aab3d4c141cf3f04d7062c79542639d9a08820c5c53503160a0c1358eed1d96098a0c5c18b1e3914d675a85339d1a3a820f2ce1d03c90a7e70d81e484bf0a7c12f85332381097e12f91c8853f0a7c29a8533237d14d612f91c687ff0ffc8c0853522ed0ffe1ff918a8a8315048bf853522e915061ff91888a5314a48be853522e514a61ff918685370a6c29b910685370eb488a4299853214dc8824299875a444a14bc2970a6e440214bc3ad221d0a3e14782970452408a14bc53f20610a3e29d903e851b0a34147822920410a3e29f902e851b14ec81e427f84fe0a34114901e851b14fc816427f8a7640ea137c26f04fe08a480e427f8a7e40aa137c53b20710896112826f0ade3fa2137c0071fed099614d82650ade3f9a132c0071fe9096614c82590ade3f9212cc0071fe5094e14b82530ade3f8a129c0071fe10946128828f01c63bcc13f425183163c82110c221051a09bc1328eee8443062c78f41e584b214a40f28253044209442a0447595ca2b8423a82fa866b16642d685a90aa906464e689d313860cd421d4133835e06440ac81328c130b1c0a2823a89d706241da408b835a024404544af835e123409d8132895709cc09f84af095511c667684eb08e10c7e000832709160c7a303c1c715fa2d721c0c1af031e056c099400980120e021a3c34719d118160d6839e8c070b2418942f9835e0be2300cec90ed23b1a2ffc7211b261c9a2fec2b51a820ae20bbc1c109d605540eb814102ed0d2e1a58cec81b306c406c45fb91a2339a2fbc8cd19cd17ce4678ce68bc7232c6734409881233aa2f0c0011301176e00289bc8baf28fc67441cd839a17ea2eac1b10db1174e5608cea8ba32af467545cf80020c7a2e6cabf19d5172e00186848b93071c5ae4309861233a22e3ca4919d117165218ce8897b12f467645c3835e04ca205c40b19d510362068cea882310446754485838e) (ReplayFast.packedGroup 6 0x33ac0d087fb130e11f2402c6dd0fce1a12401c19b033a067a400c4291f610586060865f0971033e444888b12961ec40b081a10d06033c12e4485877e121467c47ff92a21f9449247fd8ba236ec2e647fb94fe2a040d047f999d219b460785d68fef3e8c1458fa48bfb17d465d85fc86d30da41b6819e8feb22346448c4c8fe71adc56b47f1859217f23f7c18307691f7e6738c870f6217ea33dccbb0cf50e56675845307291da676487691d8d1f7674486e31d151f6e2f782a68fb306543ebc2eb05750f0617680df05710efe1df83c119f11f56151833b075d13ae2d484ea8fa70f1482f87d1a08241223e7d07520ee0f1482085748f9b166410384728f97178c6d885668f9307845ea47c7937e27140d047c18bea17ac267430f874e0c3c2fa84ce8c3b03b416485eb0bf909464e18bda80170a7c30e82511e7a1f143e0800a84a3094400547c5848a3c9a2d5d11716ca446214fcee9028e3baa0f2c1e50caa0a7a273c4e70b5633aa3e1d0ed167243aa3e0c21501c51a863508cea8f7f037c0c3879a8f7b06243ddc5430a211ee6182847f06811ede67280430a3a05140da47b58f4a2154420479f81da1bda032c065007a00e20a0c1d702811e764c189950bc11d263a48b8a8deb114c22346f18de21bd40d0479b80da1e5a3ccca870f211e5e02180388f2b035c07987548f271d6406a87528f233224387478d8ec6193435587679b221c82364cce70d661b223b2c7650ece33ea3c5ca6117c6285a3c4cceb13161aa423e44219b2610823c3c1a70cc212e23c2cce9181219b40e8867e80c700f403180388f07151428846b9942a285c32a8bed0369181635c86048f032f445e58c4c8eff06543bec2f3074d1de65f68a108b9f0ca42e7477799d2302433685d68eeb195401c818719c91c260d081d10f421c222e7c33d0b9d05d60ba816b15ad1db6330874c8ed7011c01c474d8d7e0dfa3a4c16f1705162e2c585888e331db43b58cfa80e701cc0d1470199ce321c345408b990a022a37fc6bf11a91bae1e581a28b7716ec2c446d785d61c0221ccc810871048656986ff15ba04840d345c59912168e35f8ad289ff45648ad838f22724502213c36d06d21cba02bc0ed00ae1b44213844089d7026c39e442799d230243368b55134a175a110c5a30399078e673830509fe109a086c1e3021a088223ac36d06d21cb2186c1b106090b16824905e848b3d3c0ef8f50845f33940d18651009206da095c6d719d103860958ce6813b33a452986cc80af1a4427580e108ae118c2298ceb01da02746328c5f18b633b416485fd056a0ae4349805701c203b416485fd0d2608bc34880e101da0274164869305720bbc2d68ced058a116c22684e50e9630043758390845f2d7c6428c010da5015e6428c0100ae15945aa808b01fe197c117883d10b6215c00484750b9233ea045c2fb084a0c344cd824480af16b416480ed00ae090c045874919c9091635a81a683931aec0d0409d859233b434880e101da0ae404e8c850e1e1cec2cc824504761d3204ecc010d2203b407082b905de114c23185c50d260b14675845b089a2d7c642870f18b232b46528ced0e7616642dd82450b6633e40e486d30e32197c3a6883d047e11d404e85cc8ee706ac0cf470983ea1c22369c7a71716054c42045c5859217f2275c69108a633ac0768ce90b8a0b240fc85fd0d26302427587708b8b1a44229846301da03841648ce90bfa0ae4176869318122d3c33685c50cfe04c452986b50da60b2a3b8cce90cda2d3c33f876f95ce1ad456c4751a25e45023a7c8ed034d1d360a28ce48e9733b45f686fd19c9015e2c0823b0122015c398474983061cc23a3c26905211c2e12e87b10e151d167a7885d1ea11d0e7bc8f80829f339c3d28841029e0eaa39fcce70f4a17ec0a7884089d730946138bd509d6339239ec14504691cee2cc85888e6f2dac07e47359f4623b47d24477a18211dc86146fd828a130a09bc5f3026e159a21ccc05001103f64c385e081c310e437e81f919ce322407686d108ae118c2298ceb040e080c102870f0e6215945aa846d0d7e03f456c80e1154e285237ec43903f203b4368845319d6339c6448203040a1cc42b28b550d7e1c4437e473186ea0dbc0cf443999d210e452986cc8e5f083c108819e8e5b080c102819e8e5733a42e28dbd05a51ca633085c48e2f426485047139e9e21547a845aba00e0cc480444e7a00e262c804412b8d6e2b6409585f2887333a407684e70e5207e41038c890e1e2d5467487130872322438886c6887333ac2d587110136103421c87168e5307e467344e7888207e46738b4f0e25139627384e48e372b740908ad28e33114c23183e28e2f2b7456c89970d6e069a389cc8908a633ac363871199121afc2a481370be51c3e6298dd918a11c363d88c0104ba1c2e06b88408e0b235c382468b99ce2364345470983421e3c2c24707834e0bec4cb8ade8e0b237467d4703a172433a07fc0c1017a036c07f4701832a0aca19fc33f0b9d038607080d30ea91bfe674899715ba05d42e346c78d8e1bf617d8ad886b30bb41ac40a5814a33e237dcce9060a069c4cb85c68d8f366c35b86c68def114c21e46eb89d63392366c6cd19d11b66600825c8daf26945ff85c68447088c0d144e589ca33e207ec0db01fa1d5236ac8db034d1b4e09187548da3))) (q (q (ReplayFast.packedGroup 6 0x164e2c981cc92ef01bc3ba4681858e1a022d7c6bf169e16ba4bacc6514e631424b9c145058e1cb404a823492e31b7c49689248e8702ec05b866d122515f67d884e30afa1d0a4b7c5a904691cfe3d388511081053e673814f1b361cfa4b6c4291f591b164ab86c492d7255c3d888d4926745348a78b9f126525a6835906d01921baa4b3c0c1018a1a82432c86519d5259600281a692c7025c085495f84e608ea38fc09f0e3d019e03384c492b71aec3a9486590ca0b2a4acc66511fd254e13b827119f125162968cec92871fa431282c719c91b364428887034111fe835847f20d903fe07f86cc928300fc03a81a2927f1ebc2c2493b952631323bdc98915f6174a38ec77b0c9a1c72273cfcf05b63f32071c4e701c624e47a240e381c63d7249ccf4f1ea2351c79e4933a29a21248a749318dd21a12495c2c701ee06242da412f865a12ea082c105025e0682379c09b05ae08d40decd4904650146672805105ae06f2334c2f1057e0e9c0fc8668888f111c22d86ef889a33e20eec6ef0de606820ecc1dd03b233e2493c69d042d22965698dcb15a908e658c8377087903660d1847901322294453823901b1248607682cd07e70fcc15b491d88da1cc41dd490186c6240248cc2c70e5a0ad248bcce7190e21ec34586d50bf5244e0e888388d0307e43404911929a1b7c3ac490d997607844a686df12490c46546831087132bb41c4490b968a2d5421f49098f6230045c1490785f6069c4cd8adc920b0b2407682b49203113c22248ff92ae097247dc6a50ec21c9247acb4f0e9923ce11d8d1904791dfe07b877e90333e8c1438fa48c4b0ad469282ba8c4318943108fa31f4a3e6c7c78d551f19048e39081230e3d18ee1648207057d0e066278db718ad0a6e09e838084ff0a6c31d425984b209fa273c0e31ebd0a3e40c9132851b0a34273828f20a523c6146904e91df0a348264299a1ca0a62460c0f911810b6e16d8ce48cf319e467444b5816a02c44f08870896312c425a886e91d7082441047ff85921cb415c479b8dbe1ffa2e7c36f07b6173a327cceb0b52193a004cc07001105060a08ce482c302fc0b040dd81ba1e6a388c71119cd239e24585ce8e6f272c39b46938fca1a4a344c5eb0d1121fe43f869f0c2d20164e88804909313e442447fd8ffa33aa21ccb4d087114d6149853491cb0bc417687cb8f96339a471cc8518ad238607b86d091a7322462940ef81de1702468c0fb0879233e119814519c92336871829891973004098452f8a5e0732464ca7318ca231e43d8790918b29cc6448ad88a5317ac29480fb0da1230607d819e917f03b408547c18f822d7a402c665100922f63328684916712dc39248b18e92069a3c2cce90eee267c3c243b998da0ee2456c99b0e1a069a454c2f10c8516ee10985ba8c97125c24c819e8a5319243258497033d0f4e2368446879f03e42e042838a5218ea135c3cf07a633e2122c26b050610c41228f3c8847108c2bc8cea847300d401b82389037432c14fc81b21be0a7a453c04100aa08e2452c03b009608e2444c88b11120682435c6c10d7e21aa211d0c10846430a100cc9104010f4e83583d320d90f3e836906b079e228e2b48ce88c2341ac6b5906c87a729541e98ce8852f184414b48a1a282449c897489d8fd62d8c5ea489793862fb45ef430399d22694181489399ca06f468781ba911f339c35b88ed110717cc6d085f6849b2ffc12648738306061c0cf4871980207445ea437786ee271c674486f890600fe11a803f047521b67cb8fac837f076c0df400992c2002223cc27308f121ae06c827519cd21a607687f08f272fe460385568253339c3c9813702510e0e1c18ce68adb2a1454481a08a6333b42d4832d0a61138e7d9856d1f1a3e5a202d14d229e138c2024367826e17cc1b38ad690530c1c414484989ee068c5ce88488213206489841078212041c11a48679aba1032432c6a5034d218e09c8ce480bb06ec015805c90c30cb40d14857929a159a427cb8d1b462e1a426c88118ca3162425c13d0469212600181a6908f268c2f048438f3a069a41dc2d7046920d6607824e905b266c56b4829990a3162411cce90ad241d2231c45307c21b420b2c4630592042c59881649043321c62645138a2614e240fcf4f1ea207a40f781a2896f1d8425b451f990e147a0a8c7571b2e1d6a09ac13502a2170a051c0a30345207619584ba8f87012c01d82328f1333940a286f7808e08ae0c381b4844f08ac11384bc8c7316642dd461985821bda2d5cb2d166e33ea2bfcceb18ca1e22210cceb08421742294c7c30c710a5e2d587c3052d0eb62bf8528853f1f0c1d64293853e18620f2c4e70525001e14f84e703ca001c830427f89ce09fa146c4e7051918a62738628842b0a7c10a418b83ca0a7c0c540e3853e038a114c29f09ce079411445f983ca0a7c27385f88a670a7c0f2853284a7079414f84e704a6421a141c29f03ca0a0a135c29f03ca09aa131c29f03ca098a086c29f03ca043230fc00b0c3d15062bf8540871b15fc1c645378afe14da31dc5ab0c750a663e1829885371f0c874829a903716ac89048198b56448a40bcb3707710cc64c5833119d5204e0ae85c28c070bb430145018a022fb41c847ff925a1ffa408cced0346120c19684be805706d401581ba901314045f68390857b0aec69582bc900f) (ReplayFast.packedGroup 6 0x1d52302c35d0c09295e63a8c5691d7081c0fc88eb19cd170e09e85c29493316c3874a478f561612100c20119c929164cd84248fe72b9c3f948ff911623fa521c7a7173e26ba51fccc3129624921acc0f706b1176e5ce85da944f082444682c70569249e4d289c891ff1af4493456185e61582100c20119d91b1e53786c691872ce4591843e8233046467448bd81f61cb23ecc1f90fb120061c685871001217610584fa8f9f3ca41224771a0ae33a4825905f0f9d096e5a9825a8b5f1a7430245158b86090411d45098cbe069a0b7c16f05a5141e42a885d034d14167d185e11f49058625b81610cbe140e6cc875c8233127c08c44fb8272170a273cc91049903ce06a80f31079112e367864d0a2910763da81ba8403080451f84fb0a060a9c539820903f21e4467342a7828a139a100c201054e142428282c70569029622580a4823333a43368b4f02321e12207cb31100d080651f850309f605142738201041207e46738a730f2108065398b5f054e14142a682f109f6140c0a284e7058e03b43718a3f0a0e14246008a27190a2f3c5e8870f0ee2080417586d3022612dc45e8b31147a290408086a50342069c32f83148403321467385af0d7e33a4100841d118623fc5c18665081d2906392865503691dc62a185450ee11ce639c81a6910f22144438806947f140c27d89c6947b29cc4d187368b1716cc2c54061807a018251dc2c305c60aea511ca23034128e646d88d90d410b4e67482d31b1a171a51bd0a3216928d616182e5057528ce3338684945321e430247dd934a1f72400c1cb07521d1a3eecb4f0c2b1afc64888a48c1718541d442018402339a273c5ad09790a9e5398a28848b0a9c3ee824487c30f843054007854e1f7427380068c630f8431843b787c20eda0c5c7dd031517e63ee82a70bf114ce3ee82a70a6504363ee810c88630a9c218461f854e187a005c2a700163dd47c541cb9002072a1d4c801075128c61f0908a945f0a9c7b84a2d854e3dba515c3e1211d28a665d81450a0613ec51384fb0a06271a513cb5f190a315c2d684bc8e7333a44cc86791b1a0b4a399c7330e72175a511c4330f5e2e0a50ec3050e55286e6748b4f0cce175a20fc2fb083d28664d28b8c80c3018401c49f5887a349c222443b88da03dc21d46d591b21b524f5c13b0b8527266488908938f05142cc84bc8eef2d3c3bb40f181e210ea3c3ccc30dda2492129c6df169e1a643c340a589820294053c4bd014e1302114c2a707c21f74114860b10e2094a30dc72f0c3519fe33681190cfd19665af859483a719640e949c199ca013c4e0430b96be0c2a4e0cce5027626e629681b4932b05144b74871a0aa184482b4801a342324c8d143e1a1020f848408a7721050f8667583e12105138e7ce84e28e4f32ec5af8c548be31c8c6c3872684fb237c13e8ce68bc30a2c14381a2869704ec0ac42a79eca08247b3424f99ce3e3c7cd8800831b03b422b843c825b11e42c04113822633ac53989dc822727040898c010e9204b44df89dd18822a3443841138bde044c5aa8805049d044e4eb89f502d627044cd818d054e1784222844f138e26e459c89eb0696044a2f0ca9313b90a9e4eb816b13ea27044cd818d02da0a9c54983dd15ba315c5aa85f107750a9e2f7899b13ea275c0b589c1031a10ec5aa843d054e2ce412780b30c8e26fc50a424f82da266c56e8357025a30043a4418d86ee0dcc4e48ce9181e093c09681a106ae1782089c209031a2214089434b93ae05ac4f580f901f626e41048a150c8e33940c686cd00022654460884f173a33b42d0834a938305b44e04a0f8bea17ac62b4a0b82124512503ccc3140b1f942ca418d800a06324f5cce50a3a33b20c6cce513d628120c2c18d030928166728189058e00ac4fec4ab13d927064cd89c093f315bc0f249f593ea266c42749f5950e05b40b7842493e333b4197859709890d2e09d834a93db11e40d18099047927ae0a28cec82d705ac0be884e93d30cbc25d49e785da03dc32149e58b3208ea4f0c48f0b321bf20b6c16d0326213a4efc4431ad211024eec99b109e064c2124133827a04ca4eccb2516721112136c47904d9044e5e789bf0226315a4ddcbed19ca18240a282c702f626ea131c7dd04c5275e0b48173109d274e3368b4f1495273e477906293930dcc6748c0f06ee19ac39549c79336213c0c989c68dfb33b428e86fc938f109462549c18226040c56b49bf939627440d049bd813e08d24ddc02b08f1098e3b482629373339c3d88c010e9126de67685a90a3a05144b985a1098526d635f8ade936717ac48249b18fd616124d7cb891b822e2a226c467089a10fa348cce712ae1a424d6c2c7040e0952115cce5008608aa4d5c2591f5a3f022bbc57b0aee0ad24d4c2070bd61892189c2c70625267667682070912166401f84830e9525fe4bf8c4c93271ec45c7499185da263e0fc82bc903b33941638ced028a182401581bb007e01ac241881d0345263609d84bc931710240208410930333ac3548980895f0574257425989ce09620f2c4e703c9099627382648c4f139c313422589ce0892114c4e7045117e627385f884a7139c129498399da16a40a284bb1aea12f24c0cceb18ca11f24bfcdb318ad25f63708b25163d25ee5af8bff17bd25e62d0851b0a211e8617582b282971e842c2814b1089)) (q (ReplayFast.packedGroup 6 0x19d633a8ce6963b1afc2f94b1b8c9a1c82117c01b00320074117470ba0f218c2357cce50a3a33941638b1a870b2d7c6738c870f620e143ef870b023e1aba58dc14503751fde39a87f713c12c664b481b108fd2c5e2448cec962b321c3e0444b9386112a588c99f0eed219658888648a130c6c2844aa399d2415c1e28aa293eb0b044fa485b85f6216c2ab4b1392961f943c34b1193121082532cbdf07221f9c0fa46af97161d2435781a683e707cc0d344c78a3a05142d484c693032cc44c0425f8b4a29920e5c1cb04bd2c3e4e68cc317b11e1e4968786961b083446690a1021242d48a283a9a1960ea2585cce519da123c28e89c69613034c50a434799d22d3c1a347f999d226945a787f894b719ac49846a78d4e296a0b0c0bf02c119e667483050cf219841844299a1960a62583c2eb131d2aee4a88aba960b06244904b0391e2418a580d0cd0531214e67387a511b2214a331cce9060a1bec331872a8757366c1d54abf8d4a2afa57ad05719d2412c47f905f20820f141064683831226b46928acc84bb1a0c0d0866b1296097250cc7b10e910a466428a1884d309a414848538756366c358485190a2214c67d4af1a082298a3f9cdbd0fe50f4e1b183d295db04341374ae9a0f228b2571d0ad0c192b061ee89f5889e27d254ac2f106fd2a3e1f483eb11822a123ebc17b0fad23d6336895711e915860bd85609467410447f4105933e0412515d0bb219d07ae7a781eb1ea123fe29d820d146215a482b85748dcb1b9447f49e1951e3d3a4e2c18313c126ce7a785071ea1180e16385eb10ba180a302c0b9016218124b9c015001a25ca3c7cb6310fa1e3a3bdc9c50dba28ca314c2071365189e6758b290ef50a6e246820305350a36313828c844b08941464281844a18a20e5c1cb050109a60e582688c6328ac3184a2f9456429a516ca2b2149038e0718a2e84cb3f1c1324a299eb628b20b7c16f19d1221e6d988868e131b3438446d98fda1b624f0c1fb15291dde3bb8ce892cf031c4b3492b8bde24aa298c021003a14c239bc48702fe14743c1434b8bb20d2a34dc69b1451173e4f08cec8adf122c2e7410594fe1cda068c0d1020907962b781e4955310cc56046d98cd6252c36c4a89955233b2445cce711161af44a5838293631ebc3d148ad992222b242bc3dd08a61b423d1cce70d7e215a0a6c7a3135e05344d846ff99221ebc37f44e78f5e139a365c6bd0d951a060bd868088ab2a248a640a588aa029256ec87512492b6e3d6835a95b342b485a411992a204620b0c0c102c12b5e1ee8248941b28546e28a0c95a316b4262487799ce1ebc43b85f6931f0b1c4c74a1b99d2269450d4acf85e22b36163820705752b2e22982c10da12b165a2887e915b1b4c4564ac38d6a1752281c1f913cd12e625b8503097120b664886d505f620b239ec5990e792b064df8a5d034125864b0825a957f2b9c2e94431886214fa259c36309650f6606183d8957b0bb410986428adf14cc214856e9577199441c4ab984f2182255bcca518be315a559c6cd12e9117e65c89cd168a117a400c5eb15650eb629b83ad10012ac6674849f15612ace10989e6921332444d18b6112112ac667489a50eed2aae3d684e0954f339c64886bf12ae1ec43e54a31a0ee28c24e0cce5059a060c4e04a3f8fca28fa4a4c949026124f62278442902f32945f3893d102d16461b4876a87530a7c8ac838da25e14dc8a0838d22aa072c1d444c599da131469984be869714ac2c8845b05c207320bcc179069503f63f581e1137e03f24ccc6770d16069a065cd970195145e55581e487cf45348a783e709f213dc28b416f933205bc5c64a8590e60ad226fca85154e137a4b6c96d19cd2abe27b84c4955b0a3c8a242c385860afa555c5870add2aa62608d79097513d632584f4954f33a40e889a10ff105463308150954b2e4c3b2484986c633a2411cb9f10911846518861110452a8e82f820c86270bb418949b999da051429585a5097907ce0e081f28947339402789b882df05f40b744a1840e128c25086028f7f0dd43df45bd850e16f2550c1f503a2163a37bcce50a5a1bda54fcfc504c927960a289e4953b3d645164a9b8a5a33b254cc183095d2a5e39684fa952b04e44094945928a2072547c3ff1ea1180e46082b4841b41d4518420b841608340cf40df81be180a225cb3108952a2e5ed8daf17bd2a26534914e937707e44dd474783f218222c3c4310aa90ea63a383ad0b0e0ea226ec1d109b92a164ea849f0f5a244a541c243047d0f2e83583cb20d91dc63b88a30861f0af4104830e91273394163817b112529f67a78f51103e06c42834a7b8c961e2667282c70f111bde37b8ce494f342d440d42599f820962536c1f90b3e09dc3044a6b8c961cea458c6d31161158616382070ac129a627b84f903451df607b877c88970c1422549a9858e26a23c7c78f0f4626c2022c0450071299e06f82c90b6921fe59089cd163d17e635d887e87c317e411483e112b70f14820411999d204643368b4f12b5271e4e38cec94cb116c0e6484d96be32ec642884c94c715d41f04a5d930e211a0b9c17302d22e22456cc91115a24221ecc0bd05f61ad41ec4a5b95ce1ff2153c2a719d9286e24f8a1a84fb3e8c13e8fa480ef0acc03b82b494b307d4267478599d219b46ce8b4f14b21b6c3c24a598d6a) (q (ReplayFast.packedGroup 6 0x3046728ce71912339c43a892d055a0aa42fc87a30f6627ac46080011219030665d82a9053a1c7c2cc8ce5028a08d404f8b1319ce253407b80fb056203b415686f901821be447b40c18d7e29cc64480d319ce29cc06040d381a61ecc4f582fd111a2d442f9812911da2d540d3844516661aaa069cce70d7e25343d185e3120623b447481a7097212dc06985fe8183031406080c71922291247bca6f11ed1c7e67280ed05521be414e879b166205145398a3d197613245578903070e16b4323871f046906fe02681be955f2d7c471415993d605643d9866d1721244601f807291ef2c8c5a289cd163d204e5aa86bf12211f8e09e88128f8f06843e387e284fb3d447a78fa31f4a09f447b83fe8d0733b41968aae841704f400b820b0b3200fa130cb4f04c117ee2f48682823f17ec08f856697370f7432445478e5a2412133c2ef0a8e099a5cbca7308c633aa569cb4f134a1c6c56983050d761f1c5b9473996c22902345c2f105e61c3233bc6b715ce2b7a0f1cce90cee1a2c0f187388c3b081c30e45c196be30045ee42d1887e2d5430a41cd85a20732260c187124104ee676813b091a1302238c3790006088a15bc2f112960ada054c08f01521702139c47104e52e565fb8c050e09294e1b58b368613294c1844b93833e16844f5449d99da0ca424e4b91981220e2394cce914a61ca23eac7d503450ed643983b4971f2ffc148425785e20bac12b875297132d7c5ff8bd486070d8c1814ae385fa18e23e4cb5f17fe1f22462cc8511c636cc626429f853e2b8c86647f38d6e2b9c6448a730fe623125c3cced091209ce67681a3090609ca5c2c7b302be159a5c0c655072e28525bfc331138d24c65b581f50cce24c2509ca13142d13ae16b84ea80c7018c0cf4b2786ae13223c1c17f0f0508de2d48236848b09146724a3f911a28fa2e8cceb017a030c17d8a730ba11cd6214873519cd2c4e2cc82070c111a360d086650d192bae16d892d05690e6607182151e5102961cc80a4852b353c14a412f825e33b2432cceb16622192486c88d121918e60ff8638860f02cc18340c9819233a2562c0b9164d2a3e6b88a8e94b729bc562479b91021e6a50dc0b1143524c605889308fc71f8c52d46cb94ea1b2a55fcabf19d51a9e3538cea930326046754a5d90ea2c4a520ca7114b92136539884c910731546e88c4e86c3220c673431f86c20c7a1d5cce7075617ea099c493026525964768964902f318440b46e594ea1b922fcca750bf1088e11190c0886b02d405d8c85086927a600e8019103d2506011801f103d15762d68c650aba33ac6ba89e88f9f1c8c16d8a4080e7130c03981ba86df0dbc1ba872f06de1cc443984ae8e77051416388eb1281194e67681450a5a156228ac65319c9092e2cc873b058e092a192c7a7096d0a861928cea852b0a5415085148b4732442d141c183820de21d7c7cf19c90cde67483371a260eba526c33f0801274e5a7866d16fa265c52689d287cb2bac59f83e48f3732ec3cd4b5d99da16a4676832916b92b6e6048ada960b17bc5824b79891e1a5a4fdca530b9527de228844903b11396228844909c909ce19684c4824727ec18289f7024504be534812f034505de1398176837b05142d481bd1329131e13a8b788847121c0d18483065a131a111d0c30846088a5bec4b7034e1ad43ad479f8bde1e7a039c02b00e50ece1df83b2864b0c942044b7b8bde2dea1d0c6e90d0a191c1d045dd8bba073241dc4870bde0dcc41d4b7b86e610ea50ecce91812287211bc099046d2de604c82329427361c5094b778cde1d32498c9d103c224c25b1c72d0a99286e6748bff14352bde2488cec8dd71bac5ec426d84da339a18fc33d063d12ae673870510ea19d20c7c1f9058e12aa0acc1f9031e04f40ac440196c630042004aef95de2bdc67d4b7581da215a5b9cc0f13a50c7667681a306560c725b8c9a70cb92dbe866829e878f0f1c4a9498d931a33b213dc96904f609aa5b3cc010a861eb45c14b5d99da051424e46eb9baa2f5a10cc6eb14be0862433cceb10ce102a2becf81049e3e742be4b5b86ee27341dd4b5982f633925abcb55168a11021c9cbed037502961c980a496a3339c4a68710969b2d3c35a8ade969702442dc41fd8b4207f22b5c3d10ad5207e40f8ce4919f24b42d4809905b6233a410c88d10412d264468c4c968f32e454384c89687082444083b488bf2c94543845e955308243f847b799ca0b5c3db4a6191821cbc3d042218a56088251bc9c317da14744bd493f859207e41e0483b8a3a1ef234ccb5508da1a62375c70514c2086216ec229146d097e28c85dd05ba097a2dcc14510750f561ea86ea8b3b0b7c554406780ce12f2183c307127d099e23585b90b39021e1d9808704cd2bd63d9854881e30bf40784add929a2b721e6c3b70c650f2e23c83cd12a5039e073843c8193083457a83cb019214144fc4b3b98ca0f8a522c2fb148a069a12bc6bf19cd092e1258257047504ce0fd813283fb067c0fe813291a722344694b37832a17bc2884b3580d20eca595cb5508da04a2142c289050a068a0aac15503a917de2f185f71b6a339a0abc14902ae178a436cf8110da0962130c94d04c12c9e183884681e311b407842659f5a09924b2c8e912ca17824d8c0070419248e6738c911361247e48f892317a91c8632687630e41) (ReplayFast.packedGroup 6 0x1276442849c83172a140c54a2da0f628b24ead07b145d18c683d863091e341e4517462b91e218aa477c8f120c9219e477862a906b23bc83242599f5e09621ccc3991f09002e1cc800a81c7038c7c2482d81c63e1a29fc0e300150916122853e8aab09142aa4535848a3e0a131c2630a690a4e1318292821b043429a40b3816602ec05b8c0109b9169e43385a68fc7236441644af90e612ba2aec55d19d91a360ee868c8aeb2da441a455f96c227520adc2070ae903660ad855e803f007c06c41fb83f61f8a409c46d1025286e5438b9684af0bcc12b4639891218e2183c891060d25be05a896e8b5f2a042d7425b996a096a105c00f04151ce64e5873890f302cc50d46cb90f21b2a2b6cb450ada2c7a4afc62112bd175616685d4844b2a7c112495f92be0892542c10d052529ee6738f8f08521c5a524c6bf192225aa522c8db01a528c61ab87f493d732ec5af882087af16b42cc83d6896b2d7c25a4353858e0d4a41ac7ad106927564ea8846862b120c5348b8e81af0c543d6884101ae22c22ecc51d030a14422dfc1b108a904862e381208b0317ac5ba43cf8bb2114422041258f6627aa08ac115024a17ca055c0ab00e50976607825c842306145c940ab811a12f2047c08f01560f7c10883ce839f16fc0e74097804200641648479012e07e42c0496f81760d5c56245d799ce23a43d286bf0bc5171e2e385d68e671ccc6734611954618441064575841207e43c88ce68a5f026c4b7424980260034160824888cb083451888710ae90b8623282e10a5d0e166008384942b0c9c25e49b599ce255c3d585488b5f22542d745dd992226d22d3c40d08162ce41988a1485b3169c16c84510bb91c7e1b281950e3d12be39784af033d28f62f7890494473224422c35d18991d9e3b387248f2b1e5432f884492b72fd45f18be091d323a413c8ce68c5b1474316462fa0ae33a4315862f12b623ba4e9c51d028a08d404f87ce88fb11f458543c987920f1a3bec17b0ef9264e24f8b1092db322458e447d866211f22e6c4d90b9a0cc4153433382f60cca4b1cc7914911dfe2f7877e91d72d7c47546179136185a08ec11d12c517560c483f287130e242ea495f8afa2a7a4aac2c71509243e5738b4c92072ce4368462d891e2dfa2dec15919d90fe61988b8080bf339409f805f0475036600c802101b10ebe1d7855487ef0fe41fb82348abf1ecc2af88388383070411141d783ae04fc2de40e788a6039a315c62b0c5a21c483148fd934a2dca137c26304dd1d7e35f8b4f0ebd23de67489c30df516164b6825881e317a45bd83e901e112760d78585033e33940a3849c803b0084011801d19da165c5c348e786e6208e65d87d596be28123ddcce712961f941c247a385c60bbc67c41f183e233923acc1f905920ae23abccbb169105361b2814c8e67255c35f87ca8e2f3e6c7d846799e9e3d4442c885f19f50c26600899283ab33a44e1867883771984184406b80d2076c0ea405f80be01ac0dd46f9818233b22e3c0db0b8d1b960d386d50d6e2352339cce7129a1afc09b45f18f4e2aea2e0c5790e2d106686084192185128e67482a30aa22cd43ea44098dca288a069c6a501a50ef6674905712d218ba12dcc8b12aa2ff412d4321877a0f0c06c40c181f2030407d85a116ca32ec50242b1828a00aa156c14312bd092e672852d1af225cc53d415999ca051425140c181820564674837319762d7c502415d96620c820acccbb01820ddc1a383730fca2e220a6c51b0f75052e5f6851b17b9030615682a902ba33a408c80c1121e2454446838719ce0004460815919c904663f6877a8183057467480f701f6030467582ad05521be414e8757126204642e0824b05821dec14e86f90552030467580ed0eae057415882ad0b822304675865d134e0ca40008cbb0b5233a45a789c3126207840d086730296027c3d1840919ca1a8c59c878d029a2ffc674414d8b1e1bec39b814c829700040f08ce9138632ec49285f117fe1cca08ccce9138604644a887e5013a3024336814b13a51d5e1cf8695013e1e8a339c9c3125a33943d18609028a19cc5ff8be08d2b2a4434a45c18b823392222cb6d03ea0d5c34a424b855a0aa40f08ce500021704460415d8fca0304675879b02ba32ec15682a90df20a7407687a3013e33940a2824b16721f3c28e865884971e6c14e86f9055203040ae80ed19d61e8c04f85f11206208c47e80f7056211143cd829d0df20aa415680c102ba03b467587a3013e17c44818ce51046051447e8cbb056206bc4f587b30a92092c4028b26888b321446080010652239c19f845f088a2d543ac87570d76199420081a0904732ec0608ceb15260f7426447a3932a339238fc51b0a9614422e0c9eb0b8205e438f415d99ca05740608ceb055a0aa414e879b132a16a40a286090ce702642d48bed00e60cb411345c182f219ca0aec7e519ca1d843b180c119d60ab4154815d118232ec5ae85c08e3f1ecc34b415d93d632143d9869702f205744a88c0116be22c234bcce7111a1e8a094c51b04021442060c84d19ca05141588cbb190a030407b80fb0e3e0ab415486f9053a2c4c2cc827504f208d404f80d302522d7c47b8c010d2e2d7c0a28cbb146e0a4441184c28d2f33a434b8a0491ef25443f28161180229cc5af86d3148904a62578ae281a71d845738ac28183))))) (q (q (q (ReplayFast.packedGroup 6 0x187c290914d229e09a427c865109551bc65438cb916be2312374c6f114b51a2625581ca888f458429b441b928e257467d40af815e119c2234415882a106c67c401b8036183218ecced0a5a0c720bccce502f21ba43448aa68dd322045a3465188e21ba2222c88119ce32244a686bf0fea234c2f98b6b16da22dc457878f0fda11120aac65102aa068a31bcb6509121fd22a0d0ad0a81185631a8a2b04fe18da2d1c5210c290e6e4d285a2831704343e2818a83932d3c0e4839a8c3f191430f461ba25e0a3c2c884ff0a42186a16fc2df0e0d1cde25582688e4f1914084838f22711ba640d8537225e13fa34fd12f0b2119d618d81a68c83267c2e245418a8a42d414185410c6f18f44668521141618560e591590c29188e38186218506233431e8a0b0c3f14848ac861b84d2185629b84aa8c27184c8ab428f851e1902305c28f228d042608486408b2304248a34569a17643422a2d0b90c6d150685c90d08a7f187c31145358a7e1882005c00b0c4114868c68540895746343054217813e085a246c00f152d10d6006859087a32b841e843c98d3e33aa1e3c96919d90ee61e483c6829b121c0a642458376091216cc52105b107ee24681fa860f02dc18342398bea08e20f1cb1d0ad106ee131853482f306ec65d888109922d7c0bc86f9143617bc5024179837632ec5af83b919d221e442d8adb19d2220465d84c915222d7c21a8ced19ca270c3e48179090e17bc30d801503c50ee60dd8cbb1102339c644894d0d7e17cc3938b5f099210d449188af152207843c742d1890e151437441bb83761a2467241d397fe09420b7c5c702de069a0ddc1bb01da17ac67387dd19d221d435f894d0cea3244491825b0bf2074c6738c9112461afc4a6845706c61b44168843f14ee268c0ee8b2a83a71ce458d89bf03c207740e989990fc6266c4c48a770c2a240c59f878b095632ac4978be7077116064a686df0e6d078e28e81670f0506ee0dd858119d506ee67489c317fe06ec3448ce4837733a45a781bb19ce21d464881e2922b250423848f1865a207a0c5c18b153920de1968478906714b4585478f83ba2b72394c7290df505e6107848d02f11e1e4a784388ebf0d8c49e4499893233b239bc6610ec61d7a375c44f07ba2b5c5ab830283c725340f1461b8bde1cdc1be861a8dd3146c52945bb980228621d8c8f1076227522b4d05519d22c0c2b4447f8bd616ea031c73100c5006e00d8a628047008c01088a2803702f405f847e8033006400d88a28ad315a457440db81b62c2229dd041146614ec4ea45898b66162234fc69f14ea1ff2347c2fd0c7116ee24485ba8adb32144ba40d581aa2132232cb251205035606a883308c90b4e26489c315220b4a232ccbb110213245488a8d03c225c206ac5eb01a90fbe23290a085473d144f840d581aa0e7a091c91b122a1baa06ac881125a20cc67680d5024632ec36f80b90545048e36f812319762d7c21a82a383c22492091c0a319c9035615189c305a60fbc06a82a313862ffc672892d02461ba4219891e87df2d7c67389a513910b4e65d8b5f086a1f22091c9c317fe26943448c8516be0934545812305a50a8e67480d590661e1c67582a3125a0f741f7878f0dbe32145ba86f912061a3c06a856c87df32145af83ee8f0f32ec5af843503c225c22b6c1a7133610021f7c82f100a20dc1f781a08547220459286ed1066330c15189cd0f0e03342b6439d84260e72126c9a517fe2e340a4824c90fb2d7c2738b26873b0bac37c82be854721f43f5878681470dcc2f38b7880cf33b467585970a5a0cbc227841116460d8c03382a3014601341ce45bb87ba165c2dd4b3586620cbc5094a4f965a293c5084ae799d629cc5734b23865e165c4c54b1d96061f4a538d0491319157e538855e84cb3e041324b1b8bf21672588c18102fe2e224c6c8ef158522765ff889c81ab035458d449989322632208cceb065e165c208450b96ca1fa42858bd489fb2d9427e8bed09e50616672819f030a1eda516cbed0a3a132a300ce9f0c010f4e1ee844f07a5145e6738f8f0852145a3e9cae90fa628b24d8c9b1214121b6214886c94df10a44d543e394de0f8a585c32f073918463088a3295cf2cec6754ae58fd62f5a41ad049106920e633788388c9f193c6754ae38d6e0d824d0c9a1151a168e5a785a2938f412c29d42b385e2253415940b9817202ec55849698a3a271a45ec7690aa9180675986011179228e4b488a293ef2a343fa44178e160ec4318440d99d607644fb841708192b161318f28945f3cf45174ac395d228b41d8c87120bd079e0f38d6707610ac667282c7056128a60c482c7057d152e1b9854b166d24e61788951056522f67948534908b17a424785108bef17cc41585f688df0af445e83a6861732ec185426384c62a74514893904dd0c76237831c8ba30cc42e84587990e2112218c4311356096421485868c9f114c32749f1953a1f14086485b86ae2312428c17b160d1bce2d486f2907301c441c43d195ca214442d43cb8df20afa1e3c3c707a211e21e3c3c70795093e416824e9297250458c45879f1a161a2b3cce71296159a203ccf912a6101a051c9f100ce028a55dcce71f1e10a4132cf9704c9103e2078cea821b043454e8a2912722bb2517ca851e8a28a47948aec92bf187c4af42258a7e20b4310824f0449) (ReplayFast.packedGroup 6 0x26a43f48183030e2a3c2b1819116be3004269874b17b5008e16e83af052e06f41a38ce500da06f416e83af056a2a1c65c888d0dda28fc4328963004621fa036cceb19da16a44b98671197227342368b25058e05145438c8901ee15bc4398a27056e1e646268b6505fe06641fe891903560dd4036877503ea018437383450d7a085c09b82330f720a2c3bc827287fb27345928a8719721bb451f886500462c7a17fcb6510e632241d585f30f661af4246877303e9008e494893505fd006657487d30046006428289aa87f7056c2d6834285bb06f4672834708da03dc1d7829719da10ec1fb8ceb0e720b721fbc5a9077625cc2b783750e5a25521d7c297037a2424600869108260d741d4c1d112b10c8648482dd8d2220141ae4297837a0a5c6768ce5162609e440282ad04961f9465d8658855b24241ae8a48852f06f46768347052e0ab4675856f19ca16a40fc82c712e618242578873048e03ec15f42ad837a16bc402895719da339453981f90e7216741ae85910dfe16b455c4297837a33b44848297121229cc4ab85af100a16741ae85910dfe16b413c874719c90a5e67585a9100a0d7452482790e8e3392114d0b5045106f67bc8e9f158a3e046738f8f08523e5c0de89ab1f721f9465d865884eb435c8938ced22722d7c6008729229a453c52184f908e218d41418229215a42d2026c04d1065091631a881b05060912114c569119a449c67691390e5245345058a430c3d07ee7bc8e9f01921da41d741bd88be3a7c7948ce51ef22b147c0829301c615f455d8535051a18ac673916119da0d1c25a8fb90a063acc3b48367209623bc20b81bd049607ec676838f21ae3394673822914e633b41c78ce5058e05147948ce708523e3c7bc8f3d0ce21bdc84b861b158609d48508aa30c2226945a78007190a243c3a28713120d08a61148a330a76425c28f41fb99d616a44b9856f10e61f140fd88c084970b1c0fc84890c7227145474229858e07e42d489730ade1f441fb41bd9e7a3a7c7948ce51f72339c2818eb306ce1da416381f921ae33b40a284291f1e458489383471ef244e45af8c01215a08a485691390ed233941638ce703f2435c67681451e5210a47c79161224e0d1c7bc8f3d1d3e0f140de8599162600fc13c824b19d6425c2bc80d3158618cc49989e10e060a0c31e8007161906f61a3836319ca33b429690ad18022d7c89c82c719ce07e486b814522c2449c14b834706c63394676852d078a42b46008c8516be44e43b482c719ce07e486b814508523e3c8b08f791d3e15e4539863313ba100c84b85a9031e0cbc2278321037a0fdc59884bb1066027c3718a430c150a5e67590990b52063c197844f0642131c56184bb10661514521804d08e2188a114d041146614ec2a2828305ba1664589873d055a00fc13c82970ed23ca4672912719da3cf474f857901a61c0c49989e1119a18f41148a0b214642d41d4429799d642644b983dd214242d42b488cd1416191414b90c108e20fec1fe8a430a5215cc26242dda15a151489c8ce5058e33b40a28ce708523e3c8938f7909fe449c14190ad190a44e47948ce519da3cf42bc8a730e06277431088cd229a453c5058a4309ee187c53e82dc89ff33ac84c85a9031e131c85088a30e5245348a78a43173a11c42014297a24e33b440d912f09fe45041d691550c26115414b89e904521832125cce5049633b2311c4550c45182e32a88b28807449c1418f2919ca33b479e8ac30e061884466914d229e282c5cf84f70c3e29f44d890b487ef05140de83f708061b4228fd0a104e912d665d87e50cb10d0e67682050e5a19f450a42b5997212d432c82b50fc20d0a15ac9cd19ca0b1c676814519722d7c25a860b0cb228b426587e900560ad44ce80fb01f2147c33e85ad10de130a02fc03f00be04ba338c67119d921d633784dc8ce316a433848658fca2f8c5fc8b0e8fa303ec25744178e16105c1e287d0904316bc52c431d807e0c7221dccbb16be239c4108a9308751b6649386d9086520de851861489430b1c10384a10c051e460d38b7d0d6a1b8c454837e8d2b1a7434a46eb8bde067407d83a68cff066c0fd4245a25e091230dc489138a1a3a305ccb911d5168e17d88648b230d743c844ad8f62255c2d7891284eb449c67690ad0af218cc38190b50506233440d861a846f453449984ad04ea08da012cced19ca00945ae87c48a6f1b8c375443183ea288a211c5eb15810d9e67384291f1e3de474f88bd13f10a3e0c482c70b52147402f8189058e0514158803f08450916305828f0b4507062278249087a0f6c4aa407580ea3ca412241098cfe33a205ec0c5017a339c64483570d6e03846de83668037151485a82830ad223340848521039612ac29b91590b2244bc40d8b6f0036070212ac2c704a901d65378430804b33b42d48ce50a3a05145ae8189058e25cc15881b5004a16844db872d097a01d401f88608497092c32947f786d62b5a277c4ef09751f8e5af89268f9332ec26447c58b5207e43c7c97312a91e0e5af8ce5058e33b40a28c090b52196451b87830fd200ac0978b8e8f0733b467281450b1e225c3f48983005620da394d0ad0a8a42d42b4862088633e347cb8ce713561fdc218470783a219620bcc179154e33940bd8b068ca333a45a78728839f11ac2f281ce80133204004461f8c8a)) (q (ReplayFast.packedGroup 6 0x1044c78eb305c60d9c1358771214228ac4668b5f11c609142d6860f00ea2bc200fc2c719da05140fc85a90ade03344b9801f11e60dbc2578271077201944fe848306760cb425d835f0a4e10520cdca730b5e10c2080c101004a00742fa87e90cb103362d4856f0199058e673835d0d7e0b7464483570342138419a82170469040600e8347000e33946738d2b0bd60b1c67681450bea201416e8c8902020d5c5b589cb070228b462685ad0562082401f848309760cc44b74101858e33b40a28ce706ba255c35f82dd0a9232240d0835709c21ecc19a8361104231340d6821719d62d9411a82330ade1234396828b050e1cc40328810819b25cc4394075928a3392020c7e90fca0c4a01dca730cb2132439c87e706b900962f7801c800f00ec5af801d0bea28147dc804119ce10a47bc8e9f158a3e047c78f9713560a4c071857d153e009484b865919ca3cf479482c70fc21f9c3f489911d660d9c825898d12be18ac1db85eb0ed233ac3fd88eb19da05148b08b312272449c22f8c85164e15e414e8aaf21ae040436d85ad12ce1aac304803f04f2034c4d981a71266001c126861503f64282020c03b003a17d42f580a4807717bc00e4025a27200748938ced068e3de474f8ac51f020a4c071857d1e7a16a401291610bea2d7c6008659140a1fa47dc8ce51e52257c54f8145058e09bc3b485eb0bbe179401d805f085207e40c78a6d0e8e007c4c8898f04f61e0c1de8eb3048e415c03a8f8f06ce2c0c8258771082e0ec422f90d70082449c67684a90a4e14b48a68953208210640cd4041856203340978223135e185440581b5214500ee00e80250bea19642f285df1a5617ac3b48f3d1d3e3ca41378ce5058e33b42d4897305263de40718ac50afa2d7c5028fb9153e257c3f491612272449c1a38f810ca64104433803b03f2063c5368747003e26444c7827104f61e0c75982470482415c03a8f8f06ce13ec4e78a632092010429d8731082e428c22f90d702c6435c8938ced08ce112420c84430c2a0b04032845482c710142a0403b8cb2339416387e10fd230045af8ced0b52339c20987b1190e1c1c4df8b8b02c628b4475803a836b3d441f0419b94c620da02fc65919ca0b1c67681450fc21fa46008b5f0b52339c20987b1190e1c1c4df8b8b02c628b4475805e814b19643f087e706ae242426488950e0d017e158805e80771a0c05240258bde007600e8347004a00ec67684870a8616a4672828f12e62d742ec820306e105b6198809f156a102a0b5c16d13ae0bfa012c0250642339a0abc0f708da0eea012c01d19da00ec0ab8b651aee05ac0fc8ced0b523394012814503120b1c0c786df18020ac400f89ed164a04bc00289d3064a26ba0b5cced003a055c2488493118235dc1a3837300760eec233846b03f233b42d48ce5028a0624163860905b2063c15889ed12a60cb42774157803a00ec0ab8ce481e30ec4078415799da16a40a2851d03120b1c25e84c7065a01ca078c5450c421ca42e08702819b16fc11b40a599da33940a2891080bb33b42478ce5078e173c046851d028a16641038189058e244202dc19b033a03c202cc2db13790106824905720be07ea01dc01d19da0d1c672883b037a00746768ce519d600ec5398b5f008206243d88c870b5e30043a48b831716268c02c898f00b6091c589405b94e62d7c020898f048e1d1c25685ad0cca164202cc6bf190e255c16e81570342138425c80cd12b101063d88c87111a1a5c1eb8a4904f21d1a01dcce7037a00746768ce50a3a0514675834706e60a5c0c482c703f22d7c15886af07e6263c0da8a3b0dc603e407d82f10caa1684288851304020cc46428161008233b407c80fb0b4233945368145064e00ec4608467052a16943d1404180b22cc402d88fb141a07dc0b5850703e500ee67680f901f616841778ce50a3a06240a282c7036a0ac453681f9064e029419588c1042204b414a805d007616940208484852f00746768297091e33ac65d8a730992226c44c829d900a167214bc297068e33b43f2801d06e6339460081bd12a21b7c673851d028a33ac5af8c8502c20f5c36984bd0dfa0bec19882ff034e1a6455f80d3118609e414e82a904750bfe4cd816b0bb50a5e5398cea837b00746768ce5068e20ec00e8ce5180206f42fd8297111a0b1c0c486f90b6a1eea14bcce5003a06f42e78ced091e0f1c046833116be30045218ce7040e33ac5398b31157e0b1c39e89e5013e11e400186a0837b32146758a7319ca00740de830b03120b1c070862504121e044ab8384837b339400e8ce701c2062416386f90b6903860fc82ed0a99008e62d8a56803b33b41a381bd052e0ebc17f8ceb0ade008c6768489040e16a416e880506ae255c6728145058e25cc00e873d007e21cc039809f17da18140fa89bf099632ec6228af50c05008e14b8023037a0bfc1d7845f19da0d1c675856f0b520b7440283570d7e255c6448ce5058e25cc439831d0d7e255c644820904061c4439888c107762d543a680e10a110c763048995013e18140d081f5137e1d5c3c786e301f623040b0867d09f61ecc1aa88e911da210a17fc297037a201416e85af0b390b7644889b4856b1ce4383413781ee0f4a036cced0912081c2cc8145058e0c72011cce5075e008c163820719da166407b848900da1f9465d865880db) (q (ReplayFast.packedGroup 6 0x270c5ff801b00c61b7c08c8cbb15162f5444e8b4f134a3214148824d03920d5c3ce896f0692094c4ff88f90e41018e00280070036017c673885119c9017e5a7801f00aa1acc36e86670ec21d6a02acc8716be270c5ff8b4f134a0a4412686bf09ce0c1452586670cc20d5c0d3819315bd00de38d8349060a1984525402d806e001c0028ced00aa1b7c672814502fe14740128b4f190a00b45ff8b5f1976093401180a303a9016628e8ce4805b339c4468c870ce62d3c4d28a730b0200b202ac037000a001c3ee8ce710a2339201ec763007901063b18150806f00dc36f800700360014676804119ca01362f782368083339c020866704c101066428ce70d2e26843d781c8806f001c0ca80050bde33ac00d8b4f16be33944288b5d058e339c23789a109ce1afc00f82f109c2199c3a9401f96be268427381c880370014003801b19ce00dc4e18b5f0cf6007a01ec66113f500de003877f000a32145ff8b5f02320d6c12687ad006b0d5c569401b806a001401b803d0bea006c44682d2803700dc01a803d000e33946768145000a270c5af8bff0bea2f540c08897190e006c07b82c7056233ac0de81410b5208245a789a510fa0a441268667025e0c34525403d806a00dc0028007007a223465d82d2807b1df46724037806a0014003877f111a046465d887c806b001c2b08ce4805b0bec2ee402199da149c25e84c3011a13c40d1401f90a2339200dc0f719ca06f43be82091629001600380590036339467681450a5a33a40da8035000a119c235817b19da051403a88930b3e16940ec400599d2016400d8ced19ca05142968007058e05ec0df81b5006a0d8c00f800514e6001c02c801b19ca33b40a2852d058e05ec0df806d19d206d401a802d06c6154401b82f505ca01d4449859f0b4a070c1d9401f99ce057c0bb82eb0946008400f812c806f33b415e80c1009a0afa01acced0e5a0d0c18f85ad1526056a016cced19d232ec2fa81b506c605ec163829b0a5a05142fe82bb146a03e4460802d05ea19f419e8327014e0cdc4dc83be805b2304217831e803f00d4136401b800e33a4676801f00d2001402c855119ca05140ed883b058e05ec1c9801b006e17d40db8655005a00f40ae81e7067a1cb402082a500d620140af81628083001c6748ced19ca0b1c0bd801f03b605141c98005036e19540ae80591076006c01b85eb0bea21446738805033500de0bd82c70d0219a467385af0d7e289c18c82dd104e20c44df83908037339467680c10035007e0038ced003e32ec0028ce5028a0104002800719da00dc4468b15046d00de4a686bf1912223436f8b310be600dc185404199ce08dc2f58022806f081c589805f12c9007e672801b800e21440028ce70b5e0b7414e400580b233ac6768ce90ade00142d480070536230467280cd12e6018a00cc3730bde0eea002c05919d600143388ce4800b33b467585a9000a02646728145058e265426387c304660824673828b00aa21ac6448360800b01646758ced19d215bc00c80c1000e0a6c2d48551090633944b98731033e25dc037800505d608dc0e785df003d0016674855119ce223435f8c89129a2d442fb8b8503ae068c0438005096e204a00ccced00b2001c14d8ceb19d215bc46090991d3e0a4c7bc804120823ee414080e30ed200dc759818b0afa2a7c31783b720ae273c7c0838f224e339441d8851019a45847c68f97003242b422f90d7023617d42f58f290aaa032485090b5003615a44fc88cd1032024a08dcce70d7e0b1c67683f7144e19a45aa8319105e0dfa049c223048901c616e8ce6806f001c1798ce900e233b467585a908da03dc049809919ca051416387c3046600dc08d4093800e33a4676805919d601c423682f302aa3392043cceb19d2068c19d808703ce0ddc1ba873107aa024c16080950b4d055614d85a919d21544066897302aa1cc404341b582f60d8c03780fb0ed5017e39086ab05b6090202ccced03ee017c672814504b2001c42881ff00471b7c5af8b31190a29cc39c825b099206d40118ab707ae085c44c889b070e26fc323895b00b107fe2f581fe84b30c84673405f80be07dc12c87d484d71aac0d342598bde07fa02fc00719ca33ac0ff81f710a217bc02f4241813e1cf202cc7650e4a01642ff42178dbe1fb40f083870d2907fe0038ced042e07fc672823781821a0210bc007042e214467242178642339a0ffc32119cd07ee228859282bb272c0ae41f7800e32ec67288510642339a0f9ca0b22b22dbc1c640c9a0ae096416280c8837b0b1c19941018bd204020dac20903fe13220d6c46d0ebd0406247871e80cb29cc471404d809a16b4469404d99da339429682ab055e2072020c0e30a6900ee1e8883c804b2cc435287610f9d00761e1804c800f0d1c003801d004a04042fa8d2b0bbe1794672801f19d62cc4163880514e600ec3368b4f1812270c082800915421b6c34e86bb0c2e1aac02087e90a1620241c885cd17ce2f8c2ab894905f501064c88a95131d00ee012801d0bea00ec3f486588077007401285f500763ee43f2865880770d1c003801d004a04042fa8d2b0bbe1794672801f212e3a7c1498f7901c62b142be85351f0217ac675803b15760a3431783b720ae3e3c7cb845f21ae29cc2bc842922c226ac0f1865920ae33b46728a6d1e5207e41c791270fca) (ReplayFast.packedGroup 6 0x1dc07b864305e20bcc17382f70d6203f43f48d3f03060e1454784890322041432485b1015201cc04e40a9800a001c62285ed197201dc07b864305e230ec17986b1011a03f43f4838519da060c69f8a8f020a0bdc1738cad102e30fc24486490b6203dc0c88ce700e633a460482510df62f8c59e87050fbd01ce07b81570e6202a4039410599ce1a2c04340fd935201de0028007188a339c03b895719da201469f8c430d3630c416e80750342237c000859910e6051445c823f012a103a03bc005000e310c673869b187601dc5e689bf060e1afc45a887680ef33b467380770641036e10c8705032e172a066cceb13021aa4598898904d501de00280070bda311461d80c9195a205c6738c43019a122400385ed000a310c6228c3b01962e6c2db83dd0b2e339c35f80c9195a205c3718d9d05662bac03b871100ea237446b821901b62cb42328ce9172a194206dc0fd17c633ec59f83e50b921d540d38aef01b605b438e40fd966a2844262864d09ca069c5ab831a819b03f40828b2d19ce1afc0ba80cd14262f8c3828360820b041438882f1159904160d3895702c103f600280071886311461d8ce70d7e32b43c680fd19ce1afc40b83e5019a1e2c382836081fb1b541b040cd82e205a421240cb99ce33ac3548b3101961aac51c807505e22b32065c6e306a5032636482f1159902f600385ed017903065678710817b1b8c1a940b793f209f40f240a788a20b3c11040a3873e33a44e188050eee267c384409999d22d3c3368a1d013a03143c8408d99ce1adc46d8360810f33ac5988ae680ab339c43d8c8701961c02003c34700aa0014426800680ab33946768007000a3194539808d16621aa42f5845f01461474247818906e614e451d809908fa01541fa808681470e7c15a40998312147410088448127060c547408d954e0012036cf970b0901560c4826706e60f742f3855300da015467c848108560232036c553087a11443d182c319f1001e036800706e633ac1ee85e7000a1e6c676845f0aa6339401ec5e7031228ec01e405586e60f742f3855300aa0624133837307ba179c04384810a7233e4228808d859e164a01ec18904ce0dcc1ee85e708f6123c28985b319f20b3c01e40878b1a1622036caa70009001e6758ced0b2e00142f5881700da11fc6428b5f0cb230043f487e10fce33941ab839f12c207444df8a65000225bc4d1879d145a0cc450189f313fe213c5c184990292001c412880b1182172c575808680db33940368658810f069c351834e80e703dc2368ced091217ac1ee859711c20f3c22484e50a7a33e4293827303da15aa036c06d000a33ac67687e919ce32242f5873306421ecc2b784a080df25bc0e8406d940a2d7a035ce9f0c221da40f240698c1e0a7a031cad90ad1017e856854480b70b1c0bd839c80b323a43a74055894a129c4608018809b4284531860d216a15a458081f2807b14640fd403786e6016a016c5a319d5001e25b8b99000d00ae19384910251009612684e7093e05ba011c2eb0dd5001e55284b6800b006c0028007004a33940168023023229cc0828217070e0b1c4e18ced09922e2432b848f072e0f1a011c007000a006c0128ce5005a33b4296814510a20b1c0bd8ce7037e00ac5a7802314e601b40cd81ab0dba199c1fd8257057900b64e18ced0a5a051467585a9065e113c338865309762d945888bff03722d3c4d28c85171e0c5412680371526262a015cb4f151a1902012c0050036001c2fa8ce519761df44288ce700be19c43ee8cea804700f402a401b80de006c0128ce519da00ac65d8145004500ae0038ced19ca01bc01285eb046d0096002806f00361b7c676800719ce22342d78ce5028a05ec08c8931058e01340158bed004a2d44016404d99ce1b7c67282c7111a05ec0a28059004a2d44016402b9976270c57284f317be01a40d080fd130e287c509401b8056001c00d8ceb19ca33b42d4804d17da260c19689ba809b0014037804d1976270c4bd402b99ca01bc0038005003633b465d8ce7058e22344a68ceb009a04644e181450f0e01d40158b65091218dc34389f71462220c548890d0fd60664494893509fa0d442d58063130500ae0378ce7129a223403a86bf000a16045a88b4f000e006c6768ce502f632ec1638ceb009a04644e181450b5201cc05b80bb16da2b944868bed0e9600ac27485e1119e01aa039cce719120d5c05e8674809b01bc003801b19da3394675848702fe1474298804d19da051467585a919ce253444682c700e60264119828b00eb25b4673406f800a33b4003806f00ea339404385eb1a56270c4288ce702f60b1c0a28b31169e29cc0828c8903361b74333877b0c8e23ec12b802d057a0c3c104815b175a258c3888c5f0d9e293c528841a810f001c0028ce510a21df447a8ce680eb001403a85ef0bbe1794003801b19ca2144673806f169e1afc67689c302f60b1c0a28ceb0b5226944bd8a3706020e4c035809904660a242064075800e0014672877d10a223d4673406f800e01bc0028ce510a223d4673406f800e17d43be8ce480d32cc465d8a8114fe0784279806903e900a601481b680d705ec1638ced02820ac4430898280d3270c1d0839080c70fe428a403d990e2d3c4d28a730ced00b659889c308960c141c986b903be2624501803d034d006e0168b5f000a)))) (q (q (ReplayFast.packedGroup 6 0x1aa408d812505f604b42e98173130a2aaa096cceb034e22ec069411b99d6300408d82ca824b33ac600811b8cbe1ce426e411999ca044c6758b5f190a29cc4ee8b3119d631945398b5f073e20041098c01000e15fc676852d0232290c0a28a88823333ac60086a9096e0b2c39187670cbe058416d863f01ca0bc407887d7057603e43f48873107e0004230410599d22d3c082411399ca092c676410599d219b460080f10c860bac26f40fd8cfe1a3c0ce814c81e30bc44a8864281b71f844c981d081af1b540d387a511a90056008801509e903362a782ef039d032e5178a85054503268ad84468183456422340bda2c2148205dc70b0a8902de1db8544815318c431a40a78bd604da052c7e5128500265a980088147086c10e8369084502767a78f5103d6135a04cc6f900ed02566748c09089e27d4336804713861cac52a883280c70d8c047844f00c6003c0c380fb008e10d41dd83a51065023e07c8248811b32244bf8077181221ec644897f11062a3454881d10ab6052c5238087828e157203bca93150e1f6a039c67119c9017e1988ad0805f2d7c02f4029805e00a2035c51d090e1ef200dc95700d5001e00381f904121a42003c01b0f36001a036c4670f45001e0038004807b17bc12a4007807a001c378406b990a21ec3d886bf12d6286446c86e4807b00f45af40699f1e3a7c75981bb00d900f601e85ef000e17d402fc6590fc21f9c42d403d99ca00f467489c300be279c051809880bf00f467489c3013a302440b8ce710f632244ab8853011a10e433181a7167a36f4673887b0fbe0c2446b8436807b339403589e719da00f4003839f100a00ec12a883b190a0dcc0c48c010a3a03ec07c85a10a2202a40d081d1035e1eb424e8b6711820b046b0833e807b001c03589e7100a0e7c3b48eb31f72410474f829322c201a46428c01009a3ca413181bb105a14d402f84e3050236cc442887b0d9a044c54f8357053a3e3c4d184b710ce42647cb8b83076e16148248a71007a05ec415882f0f421b8c356403d9e7a2b4c82b905f007a023a02fce9f00d6279c3b48eb3000e01a479481bb04c620140268c012272458489390d719da3ee482082930ada426403b8f8f049e08947cb90ad153e1614433904914e20edc02f828300e6214403540739e7a01cc8a6914f09ee2e7453e81e5010d01ce02f91610ed23a7c31080730e062454299408fa14209d2043ca33214208a2026cc01190a1e9c0268b8280ef30046428805102e0e7c4ab86bf139224242dd80a5055a1ec402681d10dca32b44d784b70c9a197c3ca8b3f01b501a6676800700d6279c01d8a990ade23040344073a082412447791610ed23a7c07888ff016e3ca2034c643058e01a44aa403b900a0e7c67586a91662319453988871106201c4b38c510ffa32b405d8ac715921c245738077096e00ec32f86e312721d52035cce712ae001c673887b100a0b7403a83571176231a034c1450b52149404a8a8280c715bc257403d841a252c0354007807a001c65d403d800a001c61f8073007a33b461d806308fe201460087a7009a2e0a031c03d000a001c6218ceb1302261c402839f0e1101361cf89a30e1100f6672804d00e6001c0028ced1886018c1a383dd0bda00f41b98cb90aa5018e3168980809b339400380730bda279c0438ced000a01cc00385ed073e32b461d8c43186202f469f818703062a3c402803b08fe013407c88c10c961cc40008329149a0682026c005000e310c03985ed1972279c1cf80bd02f620146768c31195a00ec23f8c01014e165c0c18d3f151e3a7c56286010fd21da475990d7102e30ec61f8c451f72190c23286d105e20bbc1718449080a018c0d087ad05f2035c5c58841028e06c435187610d6a065c0348fb920823a7c14980bd02f62b144168535050201cc00385ed1972279c30084e3153e219c67680051862310c656803b08fe20141cf8c3f1876435c75987690b2e190c17180a705de060c69f8a8f0da21124202806303422b6c82b89cf05e2300426e865f188a10044cd87ad0dca3e3c7cb8585082e41243f4837901ae269c8939139030e45841bb8b5b215a2d54319876f0506426431e87d3009a192c32e887280d3202403484690caa0d3c49b88ab0711021e67489c3013101a60f781e9025d018e893817b180244e48208293158a20b429a828109c62a7c4338f3d0fd2458400089cb1482242442389a310e60e4440490991f1e213c04789f31e520edc7cb906d11fa161482b904914e2417c02f820d0506428431e8063119a282c8ac83ad22aa4504897806914c607947a789e912820694097403b82f61fa440b8ceb010e01dc3548b310c9a197c37187fd069e190c49b82f10f2600ea05ecced000a01cc003839f187630fc6218c31100a02f437180fb01f2192c03b847f07ba300405481a1035e1004460873116e102f600385ed06a502a600089a3118204945c140778d4e0332026d05f02f63cf469f90411d3e160c04a8243047e069409f8f291e9e2c6403581e5009901ce003807300ee339462285ed0312030203bcce500ee17ec039407799ca339c35f800700e62ef45e78c3b187e311462185ed000a062406480cb0ca20f741b980770c9a1d8c0548073031202f2054c76713b22d541d1407799da069c41d85ba80e733940038cb9187631142f6800519da) (ReplayFast.packedGroup 6 0x197c17480b301ca26fc346403980720094076834700d6215c52e8ce6807301ac109802501da0d1c42b8ce5059a33b41a58b5f140e0dcc0c4848f0a261bd415f858b00d900de4a88025804a00dc049803919cd00de035834719ca33ac043808c804b0234076834700d63394166802502f2084c55e869305720bc40438ceb18ca00dc32f8c010e7202cc07984e10d59024e63280ed00d63394166834702f2084c2ea80870d260ae4178800918021e9c39c88cb0cb2116439f8665194a0f441e48708811b339c43d8690810f03b410986930baa215c65c865880d701ac1a380ed1436021c672806b19ce232467580ed068e114c16686f10da20f6c1ef8873076a0adc1018072810f339c65d87f516da2dac0ee844480e7114c36883df15961cc448e8797087e19bc5aa874c80d701ac6758805025901ae1a38ce5059a03b42298a1b0de21b441ed83df10e60fcc5a187c8804b15ec0124063a15a018a032cce9138630240988a1c80c70f34031405f980220e201ccc8910f61afc01c4037806e240c573404796821b1a020c6b70bc500de01b8cea807b33b428e814501561bf201cc0c7018602fc4ab80d6806f2c841f140358ba6017c3fe401b8af228aa00cc45f00322a9c67580350036232400a85ef1802001c47a8957148a33a467680fd14e6242434d81d1003a10cc456401b8036117a015c2c703120f2c2a6401b805600666728007002a17bc00d8ced0a360dac0478019028a16842ac401b873e32140038ce90ff201cc00d4035802a24ac672402b99d6339c0fc8015190a3194539884d16be00ac675884d002a17bc01a86e3135a339201ac01519ce33b45af8ceb109a319435485ef03f230040038035006e03f4672801519da123c64283c70ba200542a685cf05e20584043403594e6319401c402b80ca31445e8804700561b8c01e8ce48057227c5af8ceb109a30040698ced19ca321400a85ef000e0dac0fc8189006a0954035854d0056010417887b302c222c2023cceb14e6319401cc015073e1fe40648879179e221441440378bde00dc1ac4019802a0624003844f06ca011c07d883300720e9400c406f99d6232442680f119c9015600a8133032a0152033c0150bde001c1b5851b032a3394357878916c624640e280f912f101562f7802314c200ae00a802b000d010607d80f90e5e084201dc0a50e1900d600a80e105da1be4514400b8732002a012c0930aed007660083a8802b001400a879a80372694200849e802b117c672801d003621ec5af801501ee324401d800719da00d42fa893b035a00946744035800e00ec00a844f096633a45a7803b000e113c00a84b319d226945ff801d19da14b41978b5f192200d43d88927061213b409d809506ee04ac2e3817d12ae245a012c08d124d006e00a80f7003a00ec003844f01460f742f58423014e11041bb8ce916aa04ac5ff89a50606171c6728007014e33a44d285eb01ee3244400864305e21ec433588e50d7a10cc184817d122d005600a801b0bea00ba00dcce5003a00ec003802506c6006c5aa83bb0dc633b402080548037339400e86bf192200ec012831119da0e7c020801a80c70a0c089401b96be1afc60087b112ae07443ca801a80ab2d7c600895702c2006a020c00700c62a9a012c01d19d200ec43c8007003e19c46724015807600746768025000e0f7422785eb02360d8c047890116aa165c19786bf19ca192c296849900ce067c07a8014804b00ec67685eb003a33a45a78041000e113c1ee8ce9134a2d3c0378bff0d7e32445af839f004a11fc02a87dd15aa069c5798410817733a44d28bff10f232442198025804a33a2037c6bf192201bc0034041800e198429b8040803b339c00e885119c9021e521816b034d01366748357093e0132037c8a515aa2be42084069817a1a7c89c8727071e0302026c24d0241007622f801d0bd617d4017401d8076001c00e804d06c61b8c2278ce519ce10f404783db10e60b1c1f9403590022d7c01d800719d201a42fa88c5151a2a440e8855b153600d2034c00713ce083c213809519d9013636e86db08661b8c003844f180233a43fc8ab101b626945a787ad0e861d0418084db047217ac19c8bed006b15d44428883010e0be200ec01d0bd617d4017401d8076001c22790d71e5233947dc8e9f05262b141278a9f044a339c6768347078a018c1b184b3003a44e4856876900d218ac0928b5f073e2014893804d006a415c581812d21322ba405d828300de1e341f38379022501be5af8c01000e28244f78a0100de2f6a096cc8516be1ce45594035990a15d401a41258076001c2278363011e14b4197821307ba165c2948573073e201403384bd0b3a051c3f0888505f103261cf8ab0817b2ab432280bd039612ac45080c882370db44684119938e0fba054c579015103c64288ce6807733ac07888c919d603c46328b5f007617d403240c1817a0304344403b99ce33940788b5f19d615b410489e70075041634f8727017a09a408284aa82271c0c31e88cd017a282c060873681e303c45534105818203241c791390ea103c62f58ceb0226084c6008ce502321b6c36e86e3086603c432182eb020a1e9c4d7815310821f8414e410599d629cc67281190dc2084c37186db0dba0414321811301e20bac08d890307d60fa44aa411b8db61b742198c0119d6)) (q (ReplayFast.packedGroup 6 0x16b4030874500be1c4c17d8ce519da05140018025058e27a45f680090662136404f85b9046608240fc805d19ce2db4613896506c21af40fa89bf0a4500266728f4f035203b4001805f18be316c5398055058e3d4442f87130e8a01944e189d1139633a40338ce519da14ac001805f18be316c2d6806114e60094389874513d200245398ced16ca07d4262848303621a74350400980ba288c3048ce704ee033404e81c7001219e2033c4c918022d7c4118659190a1c1c1ae830f101e202c40680d10e92040c67382ed0eba069c3a98b530e3101965f68b5f0995018602f8a7319ca33b401288eb09d501561a3805f00aa081c02e8b5e80ab000c7a88f4f03e233940f5805f00c201940c48025147a01546738ced012e0f641ff40658312009416380ed0bde28f41b9844d0056015467382ef19da051412f840680ab2d7c02a406194e6017e002805f03f20824348405f99d6009467284eb19d9017610481f9099e3224673404194e62a4c675809b0b520e5432788a711e100e662680551551000e00180391045000e6728003000a00946768599007203b410385eb0d260b243f78b4b028a2a3c3988107008210f2001c00501da081c2f5861d0d260c5c178800319d2270c02ccce918122d3c3c2810880a32d3c424890a808f113467440419972196201dc025169621ca01cc005004a017201ac27900b2339a001c005000633b2013c45b0399000e001802500b9000e01380250b32000c10380f70bd62d7c41186290c3a0c5c1788693180206442ca8bdb19ca2fb45a58873028a061c24b84c314d6134c6228384804f17ac49f8823004a0172001c3e907d6000c4398ce48007000c01389c119d9000e013803b004a0b24001803510c6267201ac02505920f74675802700760fac007865b000600e4598803480730cc46768599041604f424a40358bd603dc31d82f3004e00ec01a8c0914ce339c178862913861f940748a1707160fac007865b0c520f7467583ed19ca217409c87b301b201441188a251442215420f4035800601041f58027001e00ec32d85eb004a03dc31d82f1040e0b24674846d0d2633a409a8ced0b32082c09e85c30906068c3d984bf0112017c1a04003800617ac5338ce70c5232244468039006a33b201cc0250bd6299c6738629111a15c464480030082009c00780f70c760bc41ee8ceb07d60fb41f482c919d211b422e8ced027a00e43e6809f111e175c350403580820fac013800f0076196c01285eb14ce339c07b863b05e20f7467583ed07d2081c09e85c30f9a1ecc1d588e900b2011c01a899705aa2ccc21f4041804e17ac07b863b05e6299c31481af19ce222c4738ce90172097201dc5eb01ee18ec1798a6719ce18a4445803b0db233a4473403b8bd6299c67380f70c760bcc314888b008211b401285eb14ce339c64880f70c760bcc314802705e20f7467583eb07da0fa4164845d00c2081c01d406180c233b460087e5027a053c20e805d019e2fb4091406199ce32443d8803519d901060328ce8806b003c6738025040e0b242cc813d007211cc04f89670d42016402040278bd603dc31d82f314ce339c31482fd00d6019c17e85eb01ee18ec1798a6719ce0bc41f583dd040e0b2401a8731004e33a4604869300c21ed40db8cec80c333a40308650806b00d4672406b9116019467487bf19c9019636c862880c333ac3f940358bd603dc31d82f3040e1a4c17e806100ce0bc41ee8ceb07da03743cb804319d219bc0878c09026203fc17d8ceb004a081c164816500ca2c5c352803480cf0bf40d585eb01ee18ec5338ce705e218a44e588890706299c35f8ce6806b174c5bf8ced096200d202dc715141901566448b48806f0b2401b402399ce10a47c78f79150a038c53d8022809b255c67680250592026c0a185a90a5e08cc10481f9050e01d201cc72d1096067a011c10d04c9007e0128ceb0c9e13ac194872c80332bec57e89b2800b0014003c015000e00643bf86df003d001e0038ceb003e1b8c01c8ce9002a1b7c36e8b4f0bde00640ca806f074e0fc41788ce70eda324435f8a450f961ebc3d482de800f007c3718015000e00e467489a50dbe2d3c2f780770b8a339c0fc86d70031007e00a8007003e00641688cec803f007c00a805b000e0dac01c8ce919da006402a8ce70d9629145a780ba803f0054003801f19da0b4400c401f8032019c02d8007002a17bc1b58ceb011e113c01c8ce9134a2d3c6768c850b522ffc5af839f10f2007c0268ce7035e1f6401181fd058208b4150405b909a33ac02d8881002a001c04c87c880b70064003801500b60b44676405b99ca00e46748015000e0dac2f38ced17fe123c06a806b19d626940bf81290662157c03680150bce016a036cce719221b2c20481e113b61a12035c015000e019c2f386f90fed019e01c89cd0ff100e601c8015000e00640808cec807333b401c8007002a146c00c854b0922019a01cc0391102005400387c90df201da01cc84d19d500be0f1887115d1009601285eb0bde17d4017403797da08aa012cce500d600e41f483eb10e60f74675803702f200943f2834701da17e46008739010e0bf403683dd19d63192036c1af00da17c42ce406d82f2009401b806b00720f74675806d07da00b2043c375180206ac43a8796807300e40128ceb109901b639c87e50bf2) (q (ReplayFast.packedGroup 6 0x29ec54f80cb006620d40178f8f19ce10a429f82810c56196465c90d70bea449c004801f215a15e405b87030506233402380370232145c5768f288037001c7bc80091f720084673801f002a1fa43f08ce51e52012c06f82151d66038c086802312be00cc3158ced224e00d42759041212e20d401788511e7a2bb428b89c7023202a400d827f215a15e439c90b50dd20a6486b80370091008600a801f00060c2c076803b0592322402185f50d260ae4010889114e61c3c2d6803f19c90086022803b003e000c185801501da0b2402185f505720bc43498029009632246768ce514e61c3c2d68020807f33b4178801f061600a400a804b004300fc01082470709011600f8003061600ec0218029112a00742ce4043803e000c6448b5f1802133c2c78891112a1f9c2ce403b841207e4348403399ce3e3c436401f803e3392014c0150bea21a200fc015005200cc00f8cec8053005416b8ceb013600cc0218ced08a603ac327839502160cb402981870076068c014403399da0114549801519d6001c275803303f2080c67383db10e601342fa8cbb19720e9c1788073073633a2026c01519d6001c67684eb152623aa022c0ed002900ee01d804519cd011e0018046803b02d4058801c8073322401c4049800601a2023c10519d9002e673800a808b00540264041840a03ba01fc0070c1100f600380968077001c0c74031800e29b2000c0050592001c1f48c8907b633ac03e807f010202140008a9307362d7c01885f5085a1f045078587112a16b4676801d066e33945ac84c5045e028439d4031800a00ec0008031007a082444a835d0fe2007201ec3e915263224002803b00621c3c67285ad19da001c3488759048e1d1a01dc3e9152627aa018c0ed000900964018a3c800f00940034021800a0b5c6768145004a05ec65d87e9180200f46768005007621cc0c48cb901da05ec60087e919762d7c0c3867d004a17d416b8145012e1d1c0fc875900420bc41778049007e06a401881ef098612f417484d5099a01ec10f403f83662fb4293852b1012074c4a98377008d00f667386910f62082444a8891007e00844ab89bf0092210428084d0807700140128ced040a2d2a010cced028a0014012847305ae120c2fa8cb9009600ec076848b093601f415c84c300420c8c03d856500f214ac142843d015a1bba01bd0ad0af229e201ac0150fd20562016c07103b9009e007801106fa039a00cc1450de5002e4468c890acd0026672800b13c2015400280ed059200242fa8cbb0032114c01383db07be21cc1da83a712420bc467385470406010c039811d11ea33a2013c0090bea0014389805501da002c00c84530e8a1b0c3688b5519d2302447b4019808a00140048cad194a002c4d98ceb131200646758989195a32947a88f4f10b2217c6168c5b0cf2143452f805b0c4d0066013801900b1009e5398420801733b401380050592002c2d485ad0e261d1401280410059009e001800b0b5233ac2d6820903f2339c6448a730e1d002e0d880c519ca1d1400282c9004a33b40a2800b19da339400282c9004a06243db803d092216843968b4a8017002c04d84eb0de608cc1048ce7006a3224571400b8e8a1c4c6758477212e27a40d88ced08aa33940a291270e6a0154001800501da07ac7a88f4f03e2011482080251ef20e6400582c9001217d44a08cbb1f720a0402f802700be3d447a7885900123294675885f195a166c65d8ce519da06c440f800501da17d41988323084201846178c2518b60174260850d074e174c1788114804f009c7a88f4f10b2000c0048ca519d6217c656859b1bb232ec6728145000a03b42fa800d00220174260803712aa0e9c673820905e232244b186b7022a047c33c850d06c2202c40a85d3024e2f6c4f18b3f0c0d009e030849b00c607e41f9875905de1d1c53682350352089c1a38027010a020c057840680c744e445190d719ce3e343f1871720ae0ef454f89cf15d2018a030c00501da339400485f512321cb401d405f94e633aa02ccaff0cf1015665c8008809717d465d8904808b001400485f501da32ec02282030fde3392022c0091976001422b80ed059200942fa8f511e9e012c00480551976001422b80ed0bea01640fc847519ce186421f8b5500ba0e9c02282f1022e2dda02cc00900aa32ec00280ed059217d4482886905720bc43498ce50382061c1bb836906c60b042c1805902221b0a025cceb00be01841bb847506d20d8c43482b9012233a4178869319ca013c0d288bf047a0164025850307fe1fcc673406199d6017c02a8a73001232ec6568ca5000a115c07682c9004a17d47a7818d087e019402e8a731e9e056c396808500fa01846724065857202b43a2871319ca06940168ce51ea23d3c0f885f50b5a30bc6128c5b05c200fc11d867907fe071c4a9888e80c306a4153405f800a0b242de405d830e339202accb900130014004805f165e3d447a7885f10b2000c594834d14e62d7c62b8c5b0a1a301c4b040098006017c5398aaf19ca015416380090b7a1fa432c40098b5a3394676814500060154012805f058e27a47a8800900ca33946768145058e000c02f85ad00c21d1438982fb004a27a419884d9013e16e4119820903f201746738c2712ca1afc1b04065897a12ec5b28d7500ba00fc6008659190a29a44058b8a8013) (ReplayFast.packedGroup 4 0xd1c6768001000a00240018b0519c9000e0028ce5000e002c67580ed00060004002800906e6097c0fc8a730bde11346728c85031200ac018800f16be1e8c1eb851316961682005c00500320002001ccb9150e27345a2897c800300240008ce712ae003400880170f621522000c45f000a339c2f780ed00160e6c674801500262b2c675801b000a339c005801516be03b42f78957032a000c2a38aa9179e000457b80568037007403884130b39005e0028209111a0092009c0050026005c10180248017002c5398cea8017002c539801e801700142f7802319d2026c22980ed15262a1c3cf89df004e00843968a91151a006c00587ff004a0444020401b800a33a42f7801b0a1e151a005c7c719ce06bc3d5816700161b040204023950e001407684630bde29cc00f4021800a004400b837b0c31006e673802d0d89003e002800d001e00440c24003800600e200ac00313d500260108ce7002a07e4004401585920052004c82300120084673801519da00f400d86590bea00a4076875905e2005422b8c01003e29cc64280510ede33940a2804f0a5a06cc1ff883d1082197c3d3808a801333b40038015001213ac67240098042339c00a801b0cb217d41e08eb3005241047dc9097000e00847bc8f3d0732))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808900080200000009000a000000000000000084000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808900080200000009000a000000000000000084000000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808900080200000009000a000000000000000084000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 86, 91, 157, 159, 172, 175, 205, 215, 228, 231, 235, 243] 0x808900080200000009000a000000000000000084000000820000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
