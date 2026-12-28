import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1111d9)) (.fork (leaf 0xda1942682d) (leaf 0x131832))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15e2444788b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xd1d9c244)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3a4728a5)) (.fork (leaf 0xf21dc39857) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1822c4578a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe95cb252)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf61d439853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62ec5582b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdf5b724c)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d239c72869)) (.fork (leaf 0x2022043f841) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc2d7e23c)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4e891) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xf8dea25a)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f636c6585b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762bc568ab) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023c4748b1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd8daa248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb9d6c236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x7)) (.fork (leaf 0x1be2844f81f) (leaf 0x148860))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf0dda256)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce394718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148689510))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xe3dc037e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d638c6586b)) (.fork (leaf 0x19623445883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xc9d8c240)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x15629451883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xff5f725e)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 14 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6585b)) (.fork (leaf 0xde1ac3382f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xda19426845)) (.fork (leaf 0x1622a452889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16224447889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd55a3246)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da39452865)) (.fork (leaf 0x106a0b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb5d64234)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2023f4768bd)) (.fork (leaf 0x14227c4d897) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd219431825) (leaf 0xed5d3254)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x116a2b)) (.fork (leaf 0x1e61dc39863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1da2b45282d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12781e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d239c54869)) (.fork (leaf 0x15224444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xba1340e80d)) (.fork (leaf 0x1822844e899) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xfbdf03de)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c437869) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e440879)) (.fork (leaf 0x1762bc558a3) (leaf 0x1766e55c8)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdc5b124a)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11d88a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x6a054)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xf4de2258)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1d639c718a3)) (.fork (leaf 0xf21d439855) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe6dc6250)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2744680d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcdd94242)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b452825) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1025fd260)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 56 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 19 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63746d85b)) (.fork (leaf 0xe21bc3584f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1722dc1c837)) (.fork (leaf 0x15229c52889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1161ed)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x123816)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d239462865)) (.fork (leaf 0xee1cc33857) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11a804)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xeb5cf252)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf61dc39863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1da2c45688d) (leaf 0x17d6f32a6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe05b924c)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14624c41803) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x12222408809)) (.fork (leaf 0x1822844f899) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xfadee25c)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 58 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 21 3 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x108a0f) (leaf 0x133836))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xea1cc32863)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2744a893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12589a)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1f61ec3983b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbcd722e2)) (leaf 0x16a2cc51833))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x5a034)) (.fork (leaf 0x13e25c4781f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12c828)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13683c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1288a0)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d632c5586b)) (.fork (leaf 0x13a2444688b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcbd9031e)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x1005f93f0)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10b13f) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22c454889) (leaf 0x16eed629e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de39c5786f)) (.fork (leaf 0x16228448889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x124818)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d239c718c7)) (.fork (leaf 0x1021e434839) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xb7d68236)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023e478881)) (.fork (leaf 0x1be2844f88f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd219422825) (leaf 0xeedd63aa)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023846f8a1)) (.fork (leaf 0x1e61ec39853) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422644a889) (leaf 0x144858))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe2dbe37a)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1922a444809) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc7d8830e)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844e891) (leaf 0x160eba572))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12f82e)) (leaf 0x1be35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10e615266))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e2644b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdd5b324a)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc0d7a2f2)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x2402803004003004)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12d8aa)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x13783e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe7dc8250)) (leaf 0x38c358670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x11218d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x122814)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1035ff260)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 15 7 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be3746d8cb)) (.fork (leaf 0xfa1b42682d) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x15e27c4788b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd259d338)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3a472865)) (.fork (leaf 0xfe1dc39857) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1622bc54831) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xea5cd252)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xea1cc29833) (leaf 0x110619430))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b45288d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14622c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc357f2fc)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f89d) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12e82c)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x20238440861)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1726dd2a0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3d479873)) (.fork (leaf 0x16a2644a893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd9dac248)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239c638a7)) (.fork (leaf 0xf61cc3583b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbbd702de)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x4f01e)) (.fork (leaf 0x1be27c4d897) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf1ddc256)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1de2fc588af) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe45c1380)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1962ac45883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcad8e240)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xffdf825e)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 55 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be36c4d85b)) (.fork (leaf 0xde1ac2782f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xbe15c27847)) (.fork (leaf 0x1d22a452889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16224446889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd5da4346)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43a869) (leaf 0x139842))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb6d66234)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2844f897) (leaf 0x1478de))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xee5d5254)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023846f8dd)) (.fork (leaf 0xf61cc31853) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722644b889) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe25bd24e)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f63b47586b)) (.fork (leaf 0x15226444809) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc758723e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xda1341680d)) (.fork (leaf 0x1422744c821) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xfcdf225c)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c437831) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762bc5588b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xdcdb224a)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbfd782ee)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xf5de4258)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1d439855) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3ac728e3)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b62744d81b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe75c7250)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x10e18d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xced96242)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xda19416825)) (.fork (leaf 0x1161a5) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x102dfe260)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 19 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be36c6985b)) (.fork (leaf 0xe21bc2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x20230440841)) (.fork (leaf 0x1722a453889) (leaf 0x16b6cf29c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e23bc758af)) (.fork (leaf 0x12223c46889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd45a1246)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ea3b472865)) (.fork (leaf 0xee1cc2b837) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb4d62234)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12a8a4)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11161b434))) (.fork (.fork (leaf 0x105147) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1da2b45288d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x114197) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23a473869)) (.fork (leaf 0x18628c41803) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11f80e)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x15222414809)) (.fork (leaf 0x1822844f891) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xfb5ef3dc)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 53 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x10c16f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf61cc35863)) (.fork (leaf 0x1762b45582b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdbdb024a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1f61ec3583b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbdd742e6)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x6604c)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf3de0258)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b62744d893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe65c5250)) (leaf 0x1111c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15a2744688b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121892)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x1308b0)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 15 4 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb215c2a853)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x2023c4768e9)) (.fork (leaf 0x340580a012223846010) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd7da8248)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb8d6a236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12b8a6)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b22844c889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe35bf37c)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13623445883) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x120810)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844e821) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x10c169) (leaf 0xfedf625e)) (leaf 0x1ae31c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(bitC h 51 0 5 (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee1d439833) (leaf 0x134838))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12681c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1d239c728c9)) (.fork (leaf 0x2022043f879) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11e80c)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xf7de825a)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfa1d432855) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63cc758db)) (.fork (leaf 0x1422744d895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619431843) (leaf 0x129822)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x11718d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd0d9a244)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x103e00260)) (leaf 0x3b03e0700d91ac3204c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 20 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 23 7 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1151d9)) (.fork (leaf 0x1da1b43284d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da3ac5686d)) (.fork (leaf 0x15e27c4888f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd1d9c336)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1da3a472865)) (.fork (leaf 0xf21dc39837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb255d2b8)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe9dcc252)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x110619268))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1da2b45582d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xdf5b736c)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x12622c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc357f23c)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f89d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf95eb25a)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1b23542c855)) (.fork (leaf 0x15e2b45588b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13a2644a893) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd95ab248)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3a473867)) (.fork (leaf 0xf61cc3585b) (leaf 0x13a844))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xba56d236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x87)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf15db256)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2c4578a7) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13e2744d893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe45c124e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13623c45883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xca58d240)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xee15c1b817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xff5f73ec)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f637c6d85b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x132834))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xea1942a845)) (.fork (leaf 0x1722a452889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de3ac738af)) (.fork (leaf 0x14224446889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xd5da4246)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca31452865)) (.fork (leaf 0x1021e43b869) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb6565234)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4b88f) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xeddd4254)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1181df)) (.fork (leaf 0x1e61dc39833) (leaf 0x13583a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1da2b44682d) (leaf 0x180efa2a8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422644b889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12789e)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x19224444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc6d8623e)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844e899) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xfc5f13e0)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 59 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 6 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c437851) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xdc5b1360)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbf57723a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x79072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xf55e3258)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1d439865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1d239c728e3)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762744d81b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe6dc638a)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xce595242)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x14227c1081f)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1025fd3f8)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 19 6 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0x106605262))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622a453889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e23bc758e7)) (.fork (leaf 0x11318f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x123896)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d239452865)) (.fork (leaf 0xee1cc33837) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb4561234)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x110a1f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12a824)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61dc39833) (leaf 0x11161b268))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1da2c45682d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe05b9370)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f23a4738a9)) (.fork (leaf 0x18624c41803) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc4d82302)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844f899) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xfb5ef25c)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x10a16f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xca13422843) (leaf 0xee1cc33863)) (.fork (leaf 0x1d62ec568ab) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdb5af24a)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf61ac2d83b) (leaf 0x125643484))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbd5732e4)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x5d03a)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12c8a8)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13e2744d81b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xe5dc4250)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15a2444688b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x121812)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x130830)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f636c6989b)) (.fork (leaf 0xde19c2782f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10ca17) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x114a27)) (.fork (leaf 0x1a228448889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x124898)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb8569236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023c470881)) (.fork (leaf 0x14227c4781f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xea19422825) (leaf 0x12b826)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023846c8a1)) (.fork (leaf 0x1e61ec39833) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1722844c889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe35bf24e)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f63ac718ab)) (.fork (leaf 0x11e23445883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xc8589310)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xba1540e815)) (.fork (leaf 0x14227448821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xfe5f525e)) (leaf 0x1be35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61dc3a873) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d62bc5582b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdd5b3364)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043f87d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc157b2f4)) (leaf 0x1ea2f45a8b3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x640a813024043084)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xf75e725a)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21d432855) (leaf 0x1378be))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f63cc758e3)) (.fork (leaf 0x1622bc56891) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe7dc838e)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x11518d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x122894)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x167ec829a))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1035ff3fc)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 15 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 52 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1da1b42682d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x10e1ed)) (.fork (leaf 0x15e27c4780f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd2d9e33a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d2394628a5)) (.fork (leaf 0xfe1dc39837) (leaf 0x138840))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xeadce252)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61d439833) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144681286))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdfdb836e)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e23a473869)) (.fork (leaf 0x18622c41803) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc3d802fe)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12e8ac)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x10616f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd219c32863)) (.fork (leaf 0x15e2b45582b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f63d479873)) (.fork (leaf 0x1aa2644a893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12581a)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee39c71867)) (.fork (leaf 0xf61cc2d83b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbc5712e0)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x5602c)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf25dd256)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x128820)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcb58f240)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xffdf83ee)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 22 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b634c6589b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x10a13f) (leaf 0xde19c27847)) (.fork (leaf 0x1722c454889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a224446889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd65a5348)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1021e43a859) (leaf 0x1398c2))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x11b806)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023fc7c881)) (.fork (leaf 0x14227c4b81f) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xee5d53a8)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61ec39863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b22644b889) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe24e)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19226444809) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc758730c)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844e891) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xfcdf23e2)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 21 7 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021c434831) (leaf 0x10de14426))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2744a815) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xdcdb2362)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021fc3783f) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc05792f0)) (leaf 0x17a2e45a8b3))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x12d82a)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de3ac738e3)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b627c4d893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe75c738c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x10f18d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xcf597242)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x15a29416825)) (.fork (leaf 0x15e2a4538a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x102dfe3fa)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6589b)) (.fork (leaf 0xde1ac3384f) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xba15426845)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e23bc738af)) (.fork (leaf 0x14224447889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd4da2246)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da39462865)) (.fork (leaf 0xee19c2b837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb5563234)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x2023f4768dd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15069928c))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xecdd2254)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1101df)) (.fork (leaf 0xee1cc31833) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x109147) (leaf 0x17a2d4568a5)) (.fork (leaf 0x15a2944682d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x117197) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe0dba372)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239c64869)) (.fork (leaf 0x13224444809) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11f88e)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x19222424809)) (.fork (leaf 0x1c22844f891) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xfbdf025c)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 13 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021c43786d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c440871)) (.fork (leaf 0x1d62b45588b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2744c895) (leaf 0x142854))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xdbdb035e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x104a07) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11d80a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x6704e)) (.fork (leaf 0x1be27c4781f) (leaf 0x149862))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf45e1258)) (leaf 0x1ea3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d639c718c3)) (.fork (leaf 0xf21d439865) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x112a23)) (.fork (leaf 0x1b62744d88b) (leaf 0x14585a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe65c5388)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15a2744888d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcd593242)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x101dfc260)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 19 4 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 15 4 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1a62cc49883) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb956b236)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x85)) (.fork (leaf 0x17e2844f81f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf05d9256)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61cc29833) (leaf 0x114621440))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1622bc5588f) (leaf 0x184f02602)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe3dc024e)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1d638c658ab)) (.fork (leaf 0x15623445883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x120890)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844e821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfedf63ea)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 22 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1348b8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d62ec5588b) (leaf 0x179eec2a4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdedb624c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1d239c728a9)) (.fork (leaf 0x2022043f861) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xae15429843) (leaf 0x11e88c)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e899) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xf85e925a)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ea1d432855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb155b2b4)) (.fork (leaf 0x1622bc56831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17a2844e89b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1298a2)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2444788b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xd159b244)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x103e003fe)) (leaf 0x1101d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 23 7 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xede23b846a876b16dc51c85b8839307244d483af8e061bf21ccc5630a410dc623b846485db0bac50982ec86df19e433e89be86db379c1e48de886d738ec23f8e3c8293393c0a48e5085e70bcc49943698ada1612068c0d101c604921b3c66914b219aa1b1c585148a160a1afc0d3024907960f289aa83c307844d5435b8f56047a152c2a5135d0d660a4849a83d707ac4d5435788ca26ca1a9c26904c604721a8c3a30756013c1e2812085c309c41704343826e1a9c2f385e2865f04dc2f386290bc50c3e0f58a0703c90c1618b831302410c064d9894112b20bea17ec7270e5e26fa17dc9b3127629c449b42f390ea21dc08f42e586ee11b2171c7e305c50b5e41c8835137d0b5616a82d702390b8e3f3812485c309b408e42dd8c0221dc2f142db8ce6295433642c992ae252423442c7891a118215dc461056b0b44167811c81fb26c43dc80fd0f790aa616482c702390a6e15582b102410a6673a8e8483f707ec650429783f6327a148c1fb19390a2e0fd8c9a84fb07ec64c414f829e2ed212fc14f176509760a78bb084b7053c5d74259829e2eb20c8c191174d095e0c88ba484ab06445d1425383222e82128c191173d070e0e18b88849f070c5c3424d83862e12125c1c3170509260e18b80848b002c5bc424383ae2c8a11ec1d7164108ee0eb8b1e844b075c58e4223837a2c020e6c1cd15e108860e68aee839f073c57141dd839e2b820c1cad303ba060c562421f83ba2b0210ec9a30ef1084e4cf87688423267c2f9420f933e13ca105c5fb0ce1081e2e685cf137d080e6598cb503fb09244d741fb992a000464b41f980da019a0f6c87910f6047a0edc97d11d500f64d68281007a0a220e8caf915f6072e29b89a883872df409b8b7e83232e6c3038b9c82db2e2c4fb8b8c82cf2edc5dc815c829f2ea40a18baa829b2da45b389f11679002e0058b6316a1002e0f6816703ae2c940ea8b1703a22c1c0e68af70396053c0b68191038605340058e831d022a1a005c00b152905360a68aa28387070c556419183222aea0b6c16d1595053e0a78ada8397072c574416783ae07540de81cd039e2ce459d8b2916462c4c58a8b0b16062bc457181db0306059c5618ac5157e2acc04f8ab083b72b4c56781da83db075c0ea81bd169a2d3c59e81df166a2c8c58a8b0115f2277457d41df967a2c9c4f48b2883bb0774557812f156107760b38ab283b7168c4d241d79632050458d41d5837a074458241bd83aa075c0de818302ce2b5456b8acf15862b1455f8ab3013a2ac20ebc1cf15c907560e68af283a307440e781cb15cd07460e68af4839f2b740018ade839b2bac0988aec8397053c0de8ad8829f05b40a78ac882db06440b68ab88323070c0c88aaa8387070c0e58e811cfe2a120e5c00b1525070e0a68aa0837b053c0c18ac6829f05b40a78ab682db06440b68aa8832306440de8e7f1cfa2a0a0dec00b152106460a68a9e8307053c0b38ab4829f05b40a78aa682db05b40c18e7d1cf62a020c1c00b151d05b60a68a9c82cf053c552816702da39e473b8a7c82db002c5454167829a2a620a7c14f02ce39ec73c8a7e82cf002c546414f953605364d08a96801726745444009801228d4005414b801228cc0054149801228c40054147801228bc0054145801228940054007801228340054005800a273c0034143800a27340034141800a272c0034003800a272400340018002271c00141378002271400141318002270c001412f8002270400141259346267c4dd4121934226744dc411f933e268c4db411d933a26844da411b8016266c00441198016266400441179322002a08ac98f0015043e4c6800a821b25d4005410b92e6002a084c9710015041e48f800a820b2474005410390b6002a080c855001503fe3c4800681fb1e1400340fb8f06001a07cc781000d03de3af800281eb1d7400140f38eb6000a078c759000503be3ab800281db1d4c00140eb8c36001a074c619000d039e30b800681cb185400340e38c26001a070c611000d037e307800681bb183400340db8c16001a06cc609000d035e2f0800281ab157c00340d38aba001a068c55b000d033e2ab8006819b155400340cb8aa6001a064c551000d031e28c80068187145c00340b58a2a001a059c513000d02c62888006815f143c00340ad8a1a001a055c4e50005028e27080028143137c001409f89ba000a04ec4db0005026e00384d90009026600384d70009025e00384d50009025600384d30009024e00384d10009024600384cf0009023e00184cd0001023600184cb0001022e00184c90001021e00184c70001021600184c50001020600184c3000101fe25b800880f712d40044079892e002203bc495001101d6249800880e710d4004407188660022032c4310011018e1b6800880bf0dac004405d86ce002202dc25f0009016612e800480af096c0024055843e0022029c21d001101460a78004809f0534002404d82960012025c097000901260498004808b023c002404380ca000201fc063000100f602c80048077014c0024029809a0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x12f466c425584aa096c1018cba84b712fc6644255897a335a129c25304aa080c65c4255897e331a129c4bd19a907ee0fd825309aa3212129c4c11925092e14b824b09aa320a125c4c119210896148822509aa3202112c4c1191d0886145822109aa31fa110c4c11919087e10f825d039e2e4c12a421f82ce2efa0eec1dd04b6094c1258b9083bb059c5de41d1844a12cc0e8822103ba087c261457d90d617a43538524857726cc24482ba89a326cc24682ba899335646ad849109a1128e4d5815b05450de600084a2824704dc1bc8129024511ae4a384c887f726cc23b83fa86e326cc160847706e2281c235444f86e226ca226c8b91176113c2264573826e058409d81228acf04c41cc41c9837e07222b1c8fb121623c210ac31104290b4e4d982d3058d0b7609b82dc8ac3012c02283068abf161c51e858c8abb20a4525883083cf26ac0f189fd03cd156e4d486d3147e1b42232c9b308d6281c232434390ee0d0a234c4691365118623089b28ab311ac4d945578d9e26a22aac6cd1351154e36989a8800f001c3a842e785ce26c22a8c0010ec112c60a389228297052c258454f8e3226aa2a6c7171355152e0a085608a931efc4d845398f7626c2113c001044d14de3de89b08a3b000c28e4527826e048a174c2e913610bae17589b085df0bbc4d84373828a0dca140c1430c39019e098806684ff0a044d64027825e009a130c27f1359001600282608873051c21c406180060182292c1370bc50a7e14f89ae85130a244d64287850e26b2141c2831359148e0a58992854f0a9c4d7429d853a26ba290c9371365147e49d89b2801300244ca451b926626ca28cc71b1355145e36589a88a2b24f44d94513927226ca288c9351365118e23189b28a1f079c4d541e983d226aa187c30f135514362db89a48a1704c429045098b762692280c5b3134913f62dc89a489eb16d44d244b9801212e2126c1370d5217fc2f141cf849a073c5b88b6716d2171c4d244f3964e15ec59441cf839e2d4213bc9ab0e2e297438c427584ea09dc08e44e997d619fc5f644e786fe0472105c6770415139616d80db0cf60492271c7ef0fee26fa261c4c315a1073e0e78b5a86d70dac72144e186d639020e8c1d115f912ce2598b0c89bf26a438286ce89bb385448a8e16856734241598d0a89b730f43848c3e89b335643f48d5a89af1a340d98125000a048226acc7b062231e2269cc4b187a282461f44d18fe226fa142c2851359133e4d6828913a20a12266c23505cd132e4a18941137d13264a4894d136208d41d144c7846a11dc1d14155882a05541f744c58c5218bc08f4315931213d2188c74b13490a8e4d581f303c5093e0e381c5023909162a385b2847b18143344223854626ba0efc63d0c7e047a0ebc37b07e60e8a0eac12f09cd070e31c8633023d06f64d486d314a21b3a0c8c5fd0e061bda0b6c79b0f2e047a0a7c315062226f2005c16d049e053c0c881cd1732070c11e8223001606f40ea81d716f22dec0ef824516522da42be8afa848b2c0458a824516522da45858591134909165918b1116422cdc5a48b5116bd088e1118b31048a05345a2423d848a053411e8b4916c2002c5bd424f82ce2f0a0b6cbd717aa093c0b68bc6849f07345ca825704be08ee0b38bc0839b093c11d81cf16c2073411e8b4a84772ddc0e78b5b16a1073e0e68b47168a077c0c18b2c839b060c1118b32830708ec26284c7039a073c2618182898f074457f44c589662c3a261c9a5159e141c56644c1990e001c64444bf9982001466144bd999e1e3c66844bb9b260d846ca44799c12100c705436b86d638f423c8e3a86d70dac4d944b79cca052c73342439cda0024737423d84462cdc12184b303aa2c4a111c23d096e074411144b789662c420b3cbb702ce26ac3208bb8896b0d6c49944b396120f7458544af82820482256c9b3128e1a7449d44a3847e09d411340bb804a02ea250c479124a11aa1e7cde7079e37a224dc8ff11e112662b18565023d03664d480dd01b21b3224bc7b71361125636489a881b719a406d866c8927020c09044919ab2356c18c87f913610456398811506c5121e4768a5f11e9119e23389b28907219c434811e82bb057431689aa88e326942da847100b31704092403d935a0a2401e83ab074601640278120878b0f141e38120871b0294053811c87170e341c5811c88fb26c43de8a670f7d11c64d285b5019616ca22ac7b91361114623b837b08d9113e2eb85d9137d113645f88bb117222f409285d10ba626fa225cde7118237a2222c7f50ff60492220c82f149a20c2201c403135910ee1e3812b074d0ea61e3812b075110de4d689b101fa1ee411b8212886b054c187437185820dc21adc7ad06b510ce46588c5137d0dae71d8e3d06d6252c4d844318ce228e4337442f918623244df442b90e221bc08f42a1854226ba213cbf1180d10962e185c5077510862ca85a50b1510764d586210e39078e0f189aa882f0f544de44098b26168c2c343fd9c42051c71143fb86f611aa18ccd590632356a1facde71bd2233c468812487e31d0c4d243ed8582119a1eec54913490f6e6968d4087a736840a28da28783392c1e043cb943e11a21e4c37b08c505260a48e568783052472a42ed85da26c21dec8bb117226fa1b0c361135d0d0e30f860106850eee4af8959137d)) (q (ReplayFast.packedGroup 6 0x1914090471992c621b449f4717823e070c2bc471586c2212418645798af214140ea47138ee615422e5c5cb11651c4602389ae8e1f091c1aa830c8e1b15dc2bc811e8d5b25ec356432f823e10ac301832e8e1725f4432893e8a0300ac013409f813e027428047078a1a02bc28040c38b82030c2c545879476161a380c5c30b8a26fa37cc9b1046e1b3e29a84548ccb26942df853b0a19104620883ee8acf15042b345a38b861ca42c644098b26168c33284088bef047c0e185f70d9d19ce4d5873303ca054a071c51701c6155a330c9a90e5a19ca120c241044d0d2e330834b1359198642089b081b300bc013407d93520364330406780fa019a2e5c0fb115517262e585c9137d1ace6948d3f1aa21aca37bc9630c991bc6245846c8d9326ac10286c88cef19dc09246ef9bc2182435786ed9be237cc1b68dd31bb511ee3b1855086b311ec1ac41dd9a9a358a0c1c9a90aaa293c2ab414d830605340ee46eb9a260bb66738cfc8063054c018406f936201bc18b82ec8dd32fac0ce8bec8dcf35641948d5a8063048431080310c8d1b3e0f686ce8dcb17ec45980e90ce11b8e6e38dda8dc308ec12f46d3847a181436946df97d61a345f64445982a3072067cd59088a356a064c0cf019214da073c5f90dfa039c33546dd8bce047a36dcbeb0d0a2fb236bcca3046e3292289c51314f61482369c0b10ce11ace2ee86170bbe35ec2f082910d651b2e38086ca8c9b1c0c32646d1834a10e2367c11f0bca1492366c12f049d1b2e38389be80d335446b3406780d2019a364c16503c11afe03289bc8d7723ec48089be8d6717b46dd86af1b961ac66ef8df08d5f182c25d814909aa08ec1e0825e8d5b245c00446a98e0a049234ac7050a951a4e10689bc8d23307461846738bd6145a333c001049d199651d858a8cc714a4285450f935607844fd850e8cc31c0c37d40df81d6037c37d465f8a12290c27a465b8a6a1cb42c246598c760a8a0e4c5f90391195e302854712d61bca23fc95708fe26c232ac5bf0a5e162220ec72108390ef641b883f077919464d683f7006e09fa326c5fd0df5191e0bc89f502fd19164d8823306260bba321c53b0e161bd206ac0d301aa001a320c5310b7e16221d7c5fd075d18fe4308863023d18f64d885330aae035429b46358a761c140d1c6fd14ae1be20cfc19f03460c12318c8bd117e0492273c37d09cd08a611482268c5b04ac0be462b935a00bc30f4629845a089a313c19503320c1209cc1390a4d0e261c483870239188e0ba89f902ed18860ca81990241187e4d68235080209fa30ec3830c3711dc2364619806a06640bd40f7935a20f41a589b081e703dc07988aa846f08dc4d646179ace35a418c8d4d1a5e34e230ac9ab0c421c8428c46139b86375a145cdb51b120a2a308cd5f1ae5183e69a8d488c1b343c69245a1840633e22cdcce319f113066718cfe897b130425e4597988631622c8cc4318bd163e2618c2c8aff30646164543983230ca12cc259180d059e0b38be284fb2f2c5f1425382ce2f72110cbcb17b9080e101822104a609f4655420384063392110c4fb0442166c63844fb89f6165c62d44fb89c2164462244e18986163c61744c3898615fc60d44c384b2130c604425984a209645f9425182ce09445ef41f98262004c15481f882cf09240b38bcc89af1a140d584d687331ea429481310d56150c1cc44bf90a2200a25bc85109f511e64b78800885325bc3b6436593161ffa10dc98b0ef9086610d8218817f0d9405f41b9885206e20c1c1830b4107760c18b5703ba12dc5b742498306092423c8b5886d712fc1b543fd87fa1382305c4bf09c118266f28df68be7378c6fb45f19bca37d22f6cde31be9178e6de8dd08bc336f46e745df9afe0a5a2eecd571ad9176e6aa8d6c8bab35546b545cf9a5a350a2e6cd051a3516ee6838d1a8b73341c68e45b784ba33ba0fdcc6503f516d663381fa8b6730ec62745b19872313a2d7cc3b18a116ae6078c248b533044613400b80162ffa2d2c00b17f916865ab8248830716840c18b2e8b432cac5a142439cb6090a12fce590485095e72d8e608477396473041cd839a2f9a10fc1cd17c9002e0e6800b17d1073e10f8bce839b168411d825f04ae073c0e68b968b43087c5e9459f843e2f42121ce5d04850526726814886d738e41b544e19c6e0daa26ace3309c10ff670383fc897f38141fe44b39c0612ca25dce0109650a5e6c882968523363c14843d39b1a0f4c25d8d9a87a70f4c6d4425d9962097212dccaf04b509566568254897b32a4129420384fa12f425f8ca7040632da25fc4bf198912f625e8cd283f731dc0fd424b98ea092a112cc7304491306637822084fb166c13e84c118da135463e44c18982322a2cdcc570b2f31042c8cc2b0b1f305c2bfcc0509872fbc12ccbdb04a3059c5e4424996da07720b3c4b702ce09641288b8f16d609220b3c167177512de5aa847996562cfa0e8cabf03a10a6655e81d084870a6412184b71cd5090e1218e7285330a6423c84b71cd111e61218e7087fb0ff470f84791c250ff61fe8e2a896712cc70e84791c2112ce1fe8e28852f0a5c25d8d9e852f0f4c6d64291852212ec6ce429187a636aa145c28b09763662145c3d31b4d097612e828b040632fa145c4bf1999097625e8cda84b7096c12e82031979097625f8cca84b7) (ReplayFast.packedGroup 6 0x206e34e8718902f26cc3bf851a902b11fc23b851e901f14c451b86408baf26cc3d489a908fe11dc3c345d18ba2175c1fa46d798d6120c63441cd8dae07344068be0839b07345fc480d97d62fb45018bd8901704bc21548039a42347c161879d136120066f3837d1bd1101e4d6803901460a1420383f711d910fe23f843f0a3d1ffe2a3870683cb07943fcca6b1059066e0cd819713791fde47a8a5b11d51fce4d489490d3a060a3f6c24f0c36149a3f5cbf509d21f965e3827d17ea2fdc3748bd904411f8e4d8883d0a6d1de60b687788013259c00447e192c61a744a3870a81c7038c09247dd92da122445547db838619a226ccd631aca13646a2860e8f97244c33b86250ce9141e28389a48f93072c2c645b38c0a244c45541d58b6607523bfc2c30f3226c219fc33f13791dae3a1823c8a6314c42df858a8eb306840d283048bc7344c15989ae8b6700e44d645af8b6616bc61e8c3f186a282461445e1934a2d44279814c852f0a5c2f14255852e1782112c22504a9087e10f8bf88daf07345fd45e38eb2178a1e9c7591b9909761e98d5f1af1096e12d86d704ba33c23adc25b19d91cce12d8cea87a70f4c3ad42919afa0a42308c0b70f91132618c89b1019e1a2c34384c88ad715ac4d2457b8af62692241c7331351090624187ca802b0054120408d811a1842273c08701021e343cf427584ea0474273877e8c7b18f44d4475d86aa0d843ec89a48ea71e543b5467381261d4a32cc7230ce50ede31b865883f321b44d98873076d023e00681f88117023c045437d87b21d72116c37d057e08b41bc47818f0226aa280c0a70a01084e11b821284fb0a6413e47d9907615a441647d78f1a1e2c08f47d592c214521ffc3ff07f226f23e9c071137915d60fa89bc888326cc252846287170e2c11341e5905e11042ba81e48fa335ec14847cf90e621b423147cd808e009a3e5c11f038617fc34c85e884830e2412047c9817204722f4c5e90a49159628285648f8f172c09247c59366129c23345138a2626ca3c9c9530a451bc60df86f08ed7252434e876a8c3b022c08f461b87020e0c08e44bd8c3618741c0811c865f26a43c985168117022c0428699065d0ae625e85e0856f0adc15c89bc8f83094412c84270dd22f623dfc83b10591ef66b187bb8eb635dc1e947b98b1228dc2c546778cf619da3dbc9ad0f1e0a2427f89ae8f671d1c4d242b99a120ae4685461189061d942a842b79a16342415b89ae85730ae44d7428b8c220a2a3d7c79d058226c20efc78b03bd1ea64d98463144211a2254c4a9130e26aa0bfc17f13aa05f223fc47f13511e9e319891310e223ca2a2c545023e1e2c41347a38aea2ca40a68b508a1715b4294869b0a151e860ab815902391e7e48981c311d51e4e531849480af015c09047899852136c6188c46864b25241924787864a26c22a2c7a30f4e047a285c7a70a8a142a3bec16b001a09c4016877c8f0b00b413f44d3989a134c6148c308f070b0424684508f0307a44f381e0854318c44594223935e088c50a82a0876b0ed44d2477f847e0afc314477d823a0e340134779907620a220bcde71bd20f3c20b44cd83e605e2141c9ad050a283c14141b181ee20ec4d684cd136106b60d681b113791d761eb8121119e1d721a2c34513791dc607b882c8edf35ec6ef82910edb1d646e542eb941e0baa3b5c965127d0c1e1848a15060d1da64d882ef13b60ba23b0c003064604823afc9490a2d1d7600181248c2b26ac39d86148e4b04b40bd43c782560f1c1d644fd936606fc16341b397d62fb40d581b3024101662df8058809b05dc026817889eb269427a8a4109f9016e02d8120879326cc23b83c88e4300bc377c15902ed0bce4d9896305e50cae07b8361065620c2359c14302491abe4d58571130209da26ec4dd0ddd177e26e87210e4a34646958d130d65167e26e86ae86d713741b544bd8e42177a145c7250e420a2a1e9c72107a50a6614c859e84071b5c25e41d185321b5c0e8820319fd095636b825484b71b5c12d45b78dae16da10fc299043d073e14c81ce82cf074414c8166839b0a640e645a183a20a6436b85a08b1f0a640e8858e89c30a640e884e084a7074414c825289f70a640e884fa84b30a640e8825884a30a640e8825084930a640e88248829b0a640e8814c89870a640e884c3186516ae00585aa8b53002c2d4460b89ba182a1fec4dd07f912ce26e84b28977137425d45e38e4a178a2f0c7250bc10a463908290852f1c846c082968eb71c946dc47598e4a36ea3abc16102c604720f5c9ab03d227bc0f545658aca18e40ea475582d205ac08e4753934a025428184708ea30d8442489af048e0c0a3a7c70503791b3e27f837313790c9641d86ce863b0c7419289bc84df26b41588033050d09ae135826f02391d2e4d5815705451d1e5b485c716cd1d164d581650e8308140f4473f907615bc41444ff855a0abc4de44eb89fe13ac0ea4737806e10040c0472b99ea26bc68b8d190e4f0acc67e8cdd19cd1c760a484d507821c7237ac6f514c61bca34fc69f135116961b0829c80170a642d2800b17b21ba2005c21f00151c966d788731b610a665c58b8d025907464d6829900720742390cd850696360a38ece63048515de2bb85410a151c6e0ad840f881e0fba322c4e9178d14060ac85008c5b0654316406f80de))) (q (q (ReplayFast.packedGroup 6 0x353415c87d10bda1db46ef8df107fa052437083c109aa12cc6f68ddb01b6371a081c12d1356143c0f1807f00a6120c0b781f500ea03be13f828500c61f4a06ec83b0f221d6203ac9a9136611bc2348075065e25541d540db8f76358c6ac8d5b0dce1aca069c3e3066a18441bc89ae80cb26cc1f2869f07c601943d4847308ee0f7c0de89a9065a14d44d689ab07ce0fa4489883b01a620ec4d983e50d3e0f8c3d4847307be0eb40de89a90a6a26b44d583e70ad6036c24181ef03e6161401c8285082626ba06dc56b107626cc1f2869f07c61ea423b83df075a06f44d4832d0a6a26b41f383e9122607a44d2831101b626cc1f2869f07c61ea423983df075a26b41f383e911520cc4144827f0072196c0be8055082626ba06dc4f100aa061c3678285099e00e419f86990d361f5c2b2816d0ef203f441788e701b5034e151850f03c601fc029848301a61a7c1f483e503c6143c02989b307c61ea423983df075a26b420989ae81a70a141448039005e0d2c0b985830ada15bc34c832f10b6047c3f180fd08aa03b4069810301de224c44083a70d7e119c02f82b50a4e181c1d888ab01ba042410887fd097e17d206dc0590b32036a05ec9a50ad60b4c26880fd0026149c09a805901761a140db80bc89e31cdc0be818109e2196a367c9b307ca1a7c1f187a908e6104c4d7406587be0f8c4d4832d00c90eb64d9846f075a01d42344413882613fa199c46f08e626f2196c47f12aa0e8a032c79110760f941ef83e3037a26a434f83e707d2019453586d7107614d44d689b311520b14412887d0fd20cb441d89ad0a6a0cfc4d9833106660cd44d2828904fe118c23085c700e200e4237847300f6196c2c2848303d205f402a86cf135d0cb628781e300fe014c2418865065a161236bc759134901963c883e507be0f8c4d483e707d2019434c869b0fae1cfc08f89af081e10ac4b586d68eb315a4424882e8daf1ddc2d940778f2221243ec40658f220f941ef83e3037a26a429a869f135a26ac1f383e911520b143c380650f2220ec29a89ad136615ac1988335134a09fc2318461109200e4237847300f620cc32d85850f6e120c36b81e880cb143c0f1807f00a6120c0fa832f11260e9c03b806506760a2427f89ae865b00e4038827f065a0cec23784628daf01540be44758eb211d2279c87b09e61f0226ec75909b9177e40187590bbd167e3ac859e8c1b200c30641d190f613cc36b81d08b9f200c2e743db90060f6a0b3c4f302cd1686279887b0b41163e279887b0b1d1386279887b09c1094e279825289f713cc43d84fa84b313cc43d8258829b13cc0a6442790f6109a261c87b09e6130a2d5c87b0b55002e43d800b181e309a0a4c75902910f063ac83c091ab200c69448c990f63032461c87b181523064018d2a869726b41a5828890cb26b44548865050906f64d486970e46260c2b886370e761c7a072c1bd01c921fe07e887e917b14143ed434b86962192354c7030d5122be1a5827e81cb155c2ad847f106d03762fd80dd1162039424a40eb930615c438f40dd81ba03ac45846bf874e1afc03bc3a300ee0e9a454c9ad0682194238ec75907fa1c7240bc2c1102d229e2c88224913300dc44bc129097310040bb41b991fe1bba0dbc1b9036d0d761ae84b887870e5c1e14887935a100413047599c8a25b472345a990f630342d444d3986e134a0cfc19f0eb2053a442c467110312244b685b281a302cc06846dd89da1b7243fc51701a2155a09cc129027121f64d88791107614da43dcc010d3e300a162c9b308ee0b14231487993660b3424684679366119c2304283806a0ac414148778eda377a43ac9b306f621c64d9848d089d21ae31c81c302da1c4a3c2c3490f09075e11a81d690d3165c1014867846a11dc1d5486580721612431c23507411ab642586ac90c31f5c475425189e626945a8874704a1092612484f389e626921f6c48d07d91a8e0b6855c8d431ccc680408981120c0a233ca2908cd14e635086a3023d125e4d8849714da14e2124c249029a1d1c5a9485b9366129434f87af079226c44d4869902d921664d5869f08811fd6308835505791bbe4798a6b11e115ce1c485728caf22c453488b2864b1d0c32b403b846e08d41924029807600a4142433f8b1616243dc8039090605da19dc33b067d00ae01586ee8d670c8c3fa86b284670484119835084ef26ac391827690af08946238c5c8a2b145428d47c390761f0a42ac605116d0c9619289b081c7137c071485382520e8a428c2e700960bba3e1c5350f8504f6342866a824704f409142258dae0892101c6d70405092e36b824a8b6b1b5c2da41fb8dae07ea2d0c6d70b41213e23b8377075521364b185b28a2b299428a46b38d66048223acdd307a6377c26e86091b8e167c6df844b1be1052e23a814a8d9326ac25286c8908f1d0c302853b0de90b0e161879d1361015e1b087151086015a09fc13f0785210e186804906050af619e82bd06712106681872a8e8b21a42f444459896134c26d8444878b1b9c067800307891b264d5874513ce1b2230ac8ab14e622b220ec69713561cec30a8a4d083920f63a186050dfd184e6f68def089636fc30948019bce37a44688800906f04b41d1483183ae0fcc027c04f075520b6282876a8d571a9c355811e868b0d341a248238bfe149240fc6030a49) (ReplayFast.packedGroup 6 0x26b41a0827e885f1d9c44a41e1987a1c2461f405383c2014c0f140c7818e160a209c9a90e5a198431e812487d313bc2e0855e87cf1dcc23d43e38bfa22ca1efc5ff0a49082e10581250a061392163c2cd058d09de4d5853904ed0f064c1873b0e3d0ec61888780875f17bc19743ad917a09021bcc0f90f850d2e4d6803901dd07965ec81e485ff02cc2c442d999ea26bc4d68cdf05661baa145c6330bfe1d12129c24f08c1085e41d858483cb094c0f242118dce04840ffcd590646356a0f2c4270c8a13ca0eccd591ab61b9c3b080ce837b14ac2b341b7865204820bec76508a905de342868d024905560aa89ac82e701643398503148614220b8c7d7109220ca057c0af0b1602b405a866c815f02bc063866c82df0cfc07e805882ab157c01c8135915e1622081c059067d039e3988729137d037634e89630a2500964d48025129225f43cc881a81b726ac0f781ff03d103462d0860c817f1a2c25840bd9ab20c7c6ad40bb815e160a03ec8c7119a26fa03bc12d02f9017e2a083ae807f1a6c2b34025936606f44d583df07ce0fa401f81c5004a017c15a8027135d01d64aa88890f0d01963b2878680bf00944d981bd135600fc1f183df07ce0fa402f89ae80c7233c092405f804e0de4127405d825a0e9a013c9ad005e009c14a8284804b00944d74043863234ba012c06500ba04ac1f3805f037a26ac01f89b300c60f8c1ef83e502aa01d4167803f037a26ac0ec806510760f940e983e90ad626cc03183e700be017409583e307be055403a879d03ca337c62a8c130b5626a40df84db185216c40fd85b7167a092414c81cd1192308461a8c4b18c2092c39989ad056616ec5ec8be10fd6230c60e878918ba089467388411182173c2078dd31ade14d47178913049e00944d28b5104fe0a143a380710aee0b6414d8d4519ea202c69786e70baa33f469e8d131aa223546b38d390fa2353414b8d630f760f4c6ef860900861d0c30285950b32039c3b587db00b223a4319876310d5010e3dc8bc709e615fc2cb82030b361834307828b1b92010c37684b307fa13540a483c10dc101d61f18379037e0fa41f283e307ce0f7c2078605107615ac4d48535135a244c1278025134a0a14038874305260a3c14d8635108625b432686f50a82202c2e58059024a162c05680b50cd501960de89ab007e26cc0e283e30172184416a8379135d01764d981bd135600fc4d683e700be018c02e405f818a194202ec83b07be0f8c4d4832d03a615ac29a83e900ba07141f1802f049e0ad41bc89ae80bb05dc396865b0c9e145a01fc9ad037a26ac1f183df07ce0fa41f2803f0546143c0f1807f00a626a424181f50a6a040c1d6883b01de00e41b189a48087374c6ed8612807f15ac03189ad136606f44d583e307be0fa41f289131076010c01f81ef03d22694188820100aa07fc3d489a908fe11dc29a84f1025a04a428b85550e5a1c0c0bc8037007200bc2c582b500b2118407e896d0c0a1e6c3cb86f308121f6a021c9b300fe01ec3c081e908ce11a44d484830f3a11fc23b85350b12161407280fd01a2145a01fc0650f4615ac01f8cdf037a315414c81cd0b5223246098c210b5e07ec2db89a90a6a04a40968d6f1076018c4d68e2f13660f8c1ef83e707ca26945a8874700e235143d4847f08de11dc239839f072e155428b8d2f056e36fc6f3872d178e1f944618c1d09a6318412587330b760f6c03a8285099e00e40178b3d0b16134415d84f30b8230a43c48dd309b61c0c2bf8c5d0b2e033c11282030baa339c15c8841098217b44608d131a7a23546a88d390c2e036a01fc83b0ad626b40de89ab07c60f7c1f383e5075a00fc24181f503e626a429a8585007203ba01fc3e507be0f8c1d68065107615ac03189ad136606f41f383e9122607a44d2831100e21ea44d4847f08ee11cc29a84f100e6061c4de814500ea0a1414484cf006a00e4017834b00ba017c19f85a30e6202f410a8217017e02ec0098043007e0aec230830b12da07f4302807d0d5a01dc45640db9a9a1f446b1876d0f76377c6e38df11bb60ff46f6814909661b84069c4d5078101de217805880eb104c4d7407180ee29ac06e4065935a26cc1f183df07ce0f9419a833108c60a242378473082626ba031c1bd07c60f7c1f383e907ca1a7c03289a90a6a040c41d8065135214d4094812d0d3e26b40de89ab07c60f7c1f383e907ca244c2b5806303de07a44d2820100aa1a6434d87d700e21f5c4d686110662000413f80390e2d01c63d4847f065e1cb40bc80370072162c2b2877910b6239c41785990ed5018e03289a90a6a04b434f89b3037a26ac1f183df07ce0f94069848302de07d413f828500c601c403a89bd00f60b2419740d399be06f462a8065182616ac4d587a3053207344648c210b5e07ec2db856b107626a429a81290d3e26b471789b307c60f7c1f383e907ca07a44d28b5100fe1d1c06981bd0d3e269441d8065025226ac3c880db07c60f9c1f283350c22118417f822681b701dc535875881a735143d4839f08de11dc23983971b7e34bc15b8de701a635bc3678285099e00d401c802f069605c459e858b0a62134415d86b7178e1f942e08c291ba630fc27988c3186a307c2bf8c4b0f12165c2c88c6104060894125875b19ce16ec42084c107b623046898d3d11aa354469c85dd0c2e)) (q (ReplayFast.packedGroup 6 0x45c2c4417f8d32070203dc3a714520e82029c9b31356014c03d863b01ae26ba085ccdf135a26bc67a82b3097d035e4d681c5038e09ac16684010512093c30d84fa81671ca4072407b935a10044d484db00a626945a885e10a5a337c5e381cf039a16a44648c13184216bc62a81fb0b6e26cc4d581bf185230d46258c6104961ccc4d487e5118630743c48c5d044a339c68185b9108223042e78d6f140e18ec71789ad1a8a37e43a389af19ea0b6415988d51a7e35442ee86170fa20a5c23a87bb008618342cd82030b2e15fc2798b3d0386009c3334075838a071c4d68353004e093c02ac2b509f5014e31d805511b605fc66f8bc7039e07342d488c9182630842d78c5503f616dc4d984a90cda2cf412487e5118630742698c6104961ccc4d488790f1231741128ce71a0616e442088c10b9e30a426d89ad1a8a26945a8874709e615fc2cb82030982178c46a8d3f1aa2177430b89b309520b34233896d090201ec4d684010cda14d471789ab19be374c4898df9101225e44bd882500a626cc166846712da100429a895500ea0e4c19f844d0b7e170445988b50bfa04943b3837880eb25544d982cd08ce25b420085350f520b141cf807507c605ba029cdbf04aa042c02981e3090607d42c285890c82035c15b80b304ca0fd467985ed0b36167c3068df10086377c148876c821726b42008535136602dc05c83370662186c13f82c505aa00e407e85370b1601642fe88b3021607ae462870082ff26b402a89b30952100441d89a90a6a337c62a8bc7039e07344648c13184226ac1db88c3183a134c630824b0e6635bc31d8e2f0b5216bc0fd85b709b6374c6a28df9134a2d443a3803f0ad226bc67a82b31a0216ec68b88c10b9e055459e84f302fe255466f8bc7039e07342d488c9184216bc0fd85b709a631841258733135a26bc15985bb19ea340468b88c10b9e38bc4d98df909e6150c6238c5d044a0b6446a8d3f1aa2177430b87d1052e11d43dd80430c1a166c10185970afe30a4246846705821e1c3b281c282ff150c6df8c4718ba08946738cfd0bbe379c6f48103119e23443d48059072e0cfa0aac9ad006e0a8c062828c81570bfc2c24055934a26a431d834b135626cc2538535007e304c0aa82cd09fa0b14230896d0f5226b46fc837d10ba18ec489839f0156120c0f5805502fd0df66df8569135a10044d589b3094e19b429a847f1ba619846f38de9072e234441d816e80ab061c02a434b869626921b1c8d106f90d2e4d4852d107615743c581c282ab05544d240ef805e03ba0aac63b136626ac4d489ad080228a41c0838302aa0b3425386110f8a19b402981e300f6120424181f50a6a035c13289ae82ab19444d440f18a6a170c394815481af20ec1a58362815726a44aa832f1122222c06b88f5116a02ac078811e820710046f38de90722234446786b10a6a20ec2b481028d6307cc25c468b93560e34151466d935602a41514661936626ac2538cdf18aa136c5e381cf039a23246108c29186a312c630824b0e6638bc2d485af03f616dc4d68d45135e33d41aa82b304ca1734680832d1a2e2cf446087470492173c3f288c3183a1e2462e822505b2235469f8d510bba185c12a85ed0b3e37c46ef876d0522010c306859b0406165c2bf84f316a11946319883b0a6a157401f87d6876f1f9412487a3076e2cf231ecd591ab60c7e18f8327137912e601b84b88327064c5ec461388021c82304cc610495153e34b87230a9d0ca6194853088f726b401b847a8c0f2fd4461428d851a09fa2fac8ef14ea23aa013c0a7004d17a60ab8122802b0d4c00a44d789ae2fb2044c2d1011114b629685e8802b0ad400a811c8b47344c46a44cd806e1332146c28d04c1081e10386308893311c2d14027935a09a40134293850a0a3c14989ad035606bc14d80ef00f6210a028c3a30742112402845e98d3615da0d6cd591ab60844193831f0359001615580048b4733f462e822519cd168638182808b23109c60f458f911e223422a4583884e15fa2b5cd591ab61b9c298456799d233f2298c7fb0d6510b668988d51a71108e1dd893e819326942df80c90a110866281866a80ff1b4c298405580fe244c02a4215935e08e415582a482832fac5f681b3028205da039cd45186a1114630824b0e6630c462385bb1a02317468b82251182339c2e78cfd0bbd015603980550846085410c842c80a301442ad45279a8a34fc2934493861a0c2411c84928abf3174112455b861a210c02d45578a0e1dac4d24555935a00d415882848a732cf44d28b510e8e163a293cd510bba185c15c87d10bda1db46ef8df109761c72143c287135913ee11f8226851326b41328027005e0cc413f42878512275414344d9978e358c26c86e703fe18340d9859b09f6080a058c9a50ad20b34302876b0e8619c4058852710221994298896d12c6119a298c6e50f8d149e3778107134a1d0c2b482cd11d6076c409897912f6199429380e9024a03ec44245278c0a269445988b112da25740fe83030e020f741da45258bda1db4358859e8a270f5c1ec8120808734ec6a684d90086358a0e0c6030bd101de2ab8555090601da09cc1c1027113c62f5855a8683252440d432d859a0d04054833885ab11fc196846302520b52272c953129e26fa26ac2b319b912fe2cd860c89631a6434d811e88f7) (ReplayFast.packedGroup 6 0xa1e2a789aa85070a0c4d6427f8f0a26b2046c087011909ae3cd852c818b0e0c062424b8d320a2a01fc529007d08963a686ac843b10744d5420383fa08720eec12d103d02c6058857103b901f603e8de883bb02c44c180b10c6e26a439181dc83d3231c6f441dd8e761a5c38f4173934a02540b941c18c36118a0d5c9a50a8e25ac332850d0e0e18c432b88b50bfa1dd402c41718ada15bc08f415788ee1ea2091c6010af903be213854281bb20ec2b48170816302c400a886d12fa1d4c4d440b1935202c44d240d792d61ddc43785b2817f1fe441740b1936626ac00a8071059a02bc24680b2815f25ac2a387430c0a1bd203ac1dd052101462538050802b005403a89a880f307cc0ab889880eb1a5c39185710c6e0f0202ec4db188d015613580d8802b26a400a80dc8057016424c858a804f1e343c58240802b00ac00a8027135226bc4d683bf09120b344d283b9135606fc25382c90de2102c20c835504ca1c3c044805500f214d406d833b01ae0ce2013c9a5002a00ac4d4805d134a00ac41d89a907660ee4254802680bb26bc20c883b135a26ac0df83b307721224013897d09fa11a416882cf0f42036c091846f08e6100415a835301dd009e296805c802b26a429a89ad002a0b3401583bf07660ee42448027135226944d58015005626bc16683bf07721224489841b06aa1c3c18186050e860f7437a896308ca0b7c0d54027804e100423f8477087626bc4d683550e1e09942aa883b108602c4090404382f21c940214027875627d41d24015934a26bc01580af038202fc4be89ab03e60ee44d6801505a20b3c3d08074802b26b44d583b9091211840e281c706a6005402a8401004d01d62008899004e01d415d40bf935200ac05f89ae838326a401584a9135e02fe29683b30772017407b89ad006e100414640af935214b426d8c2900560efc1d983b9091231544d58c131a8a244c6fc8b3d10761d1c2b48249135e1f9420d88c317b23074302878918ba089402e84a914d625f44178e2f015e0b040d58dbf058234bc5e381cf039a16a44648c210b5e31540fd8c3518963184125825b0eb633d468085b90e5623042e789af167a35bc4d68cdf05b20acc46a8d3f1aa2177430b87d1052e34e46a6876d09ba371c5a881c0815f21144be897912f61d0c3028569107614d423287510e2a118423f82df07ba1a7c07e86f30dfa228c05786a90d96234c05f41c189b21eea0d5c7430a5a25543c38765075902fe06180be80bb15743c687d708561a6414587a70c66207c201805c832711fc23b8454828b05140cd40ff81fe22b20bfc47f08ee21fa0b7c6350c9a04920aaca41032103764d9894901b905464b68963027326cc1668466815f1b6405786a8822f379c6f483f507b20f5c257410393561e0418780a7049d03c601a888681af26b4200826508f615a441d84a7059a15541aa8331016e02e41468287097a00e414785370b160c3442185c10a6103160a88138816726cc0df84a708cd01560ab815900aa1e82058c3230a6d014e1e98dde80a30d54132832c805700ac4d487230d2e15c431b83c0805726a4015897d068100ae4d5802b135e02cc60989b3094e0d544d4853500a6244c6fc89a5007e20ec2b481171b7e014406b8153016203143b540d7936621e44d684010cda14d44d58dd3135e19841448de71bd2040c16a88d10f520b141cb816e818b14142154051935a099406b815900a102ce4d6826506aa26cc253833d057a18ac05b805100e7186c1624057837e0fb2028c1c7038a093c30d80548087120c197402b80a220ec4d48535135a26bc1598cf5080235bc0298e2f1366337c5e381cf039a16a44648c13184216bc62a81fb0b6e26ac26d8dd31a8a244c6fc89a516a217843a385690fca230c60e8043182617843f288c3183a26942b489a90a5a2d4441d89af135a10046b780531c5e26cc62a89ab09b6244c6fc878f14d61e343eb85550fb210ac09b8699103e180c42588450dde05fc09685e51b7e03c401b81f3099e00ac358828d02ea0a3c15a8153069a0fc433882930356120402b40438aba20bc4bc897b108a010c59e8037051a0d2408b8dbf018a1a7c0df81c7038a30a41a98073099e379c6f48295119a231c28086cb137e186c05940c5935a100401b828d018a26ac0f989b302aa1d2c0f3850f02b21dac18882b50c0a169c233848d12da1bd208bc85d0b1e1bba021ccdf178e073c0e685a9119230842d78c5503f616dc67a89ad135e0acc2e684d318c2092c3998d011a2e23042e78e2f136626ac2798543188e317411282d911aa34fc6a885dd0c2e1f4414b84750f76010c08582030b2e15fc614848d037e119c16082d1059e34bc3d08d3901b635346b18d591ab61b9c0ff80bd064e06cc2708bd90326107c206857503d101464d789b309521d744d5849d107626b42008d6f00a638bc62a89a909b6304c4898df9134a2d442f0852d0ad215743ec87e50f1e1e343eb884b108a230c2aa842b026e1a6440f8603183a1bbc0bf812d0bca36fc078803703e61ac4267802b02ea054c14782b500a20fc423782930ce103c666f8bc7039e07342d488c9184216bc0fd85b719ea26b44d782b30b9a134c630824b0e66340468b88c10b9e1d1c29a8dd3167a03c42798543188e317411282d911aa149c6f38de9119a233c4638059137e)))) (q (q (q (ReplayFast.packedGroup 6 0xc2e4d8830b00490bce1ad82f2861708dc22a42c385861e6418583171361101612784a509450f865ec84e904d90f662098608870f258c34e886d011612d20f2c47f128e1ea200bc1e50afd004600b801113660e1c15d41f58f1e100c1f08486829707d424e840502950f2e135883b08690a1e2dc8cf51a0109fe2a0842a8443092411042718ae20a1a136cbe10c0d053e4d8814f0ed108be41d856d07b1089e1368226804726b4138827e804326bc010802307950076011801d045d16ee4b08795127d16de4d9848906ee0dc2207c267081d027e04389a50e860a2c424809e8b6b30d462545818b0216f2122c9a50e8609122d9cbeb17da1a2434789be8b53217448988b2898717ec48786830ce90f2e1aa84c285ff26cc17f83cb091226c4230883b058602fa25ec529097916864898854808b26c41828121008a0ba2117c305045e00122cfc78f04ce17d21e5c9b309120f2a114c23f0451166e0968622837b1e6c0de42c7858e26ca231c47f08c5165e01a819902f1108e21189b28a7f0494354853f0dfd163648688f90ddd16264158a6f105116162f7865c8afb197c4d245778bf61f2a261c9af04ca130a21fc96d087d15ce20085728aeb26c418282e88ae718b43138305006a191a0abc15713650b9623b82e4881f0fcc207441187e610422afc9ad069200dc30f455d87e610541f74135890204d22a7c3f3004a0fba19fc33f135915364d683f704ce0a0a29cc12b024114c60fe8247109901be4d8847700dd14b64d6823501e113ee30d811d056a12e611584fa85cb12241724445825a179c25c415f82be09c406c42db8a0619ec16d433791a20cda1d8c44507621bd2192c69f037e0c92295c5eb0b41149e299854a85d714fc3f387de805b029c01682ea8a4721bc3c588f488db093c23643b9893e0ee228cc62510da244c47945118c4a244c377450f92da181437a43c99366093c1e4450d88fe24ac2ac4195832a04ac0c0450188fe110c28f42a393561e84151433d867a1dc2211c9610846299428d409f8a8e027a27ec625009513ae2e8807c89bf25b424486148903163401cc03913590efe24083be89271234249404d805e013226ec9a50ad221241da4451889a11420f1c4830e46078a10fc21f17d607340e78bc714022fb21cbc4031209083e4d68039041d09661cb89a881bb1e4406e405d84b20172175c01105d512be12c84ae85b31e9416c44d98d3a1a5c42c4133883604ca09fc13f135d049e0078126876f0edc4d742ff85fe26ca075c69701d5004e0078012879726cc1e5846080cf0b440e380a500cd12f63d684bc85ab003c16a44238faa26ca00cc01d003206ca00fc023003e06ca1d9c9ab0d4a1c8c1d9427788fe252423589b1144e218a09bc4cb0845037e06f89ab104209dc4d440df935e26b426c87d7026e184411580de89b3269440c803f1351135e34f847f125a118a250c96d0941130e14d89af054a276415344c18e6a148a25fc52f0b1912b64d4852f09bd08ce28f84ad08fe08ca21cc43911dd0e2e1c5811c816726cc16680b28097217402540f1935a0ac407844bd8d6a15da17dc9b30d3a258c17d4351824208c41a844af80ba157a24ccd650f75123e11a883088f71d7c4d4444d889a26a21afc0ab06bd11e63cc87d886270c4c11c871488eb0d6c3f0444d894a0ce201ec8510079111639e86f4853b06340c5829c8877286c14f443994ee23b2184c48303e61612025c9130ddd01160258045061110d63eb86a2884f26ac0f98434883b04741a982ea87bf1a641ef42eb8eae1f32174c9b105d60ba2209cc1d186e1112024c04500920ba21d7c9a90e5a0eba0dcc535107616220aec15d03710bc611a82f0880f091c421405d84920a645f08607183e130c02e89a8872f13841cb407d80fa379a1f8c9b306b625f428843ed92c614ec37f43e587ee1c6a03dc12b00f5013e02783a2859701643dc40df8596037a09fc2ab027d0f8e1ed85d487b314ac3dc43d384021a4a09fc239054d04ce2478247027d049e093813300250f361e6843885c7151c171877512d61f7a1e0c4eb023d0efe24289bc840f22e445d8206877312141ae41e983d2379a1dbc0410562088a1d9c54d14921462191c73306450ade68b82b6875b14e41d3c86909b626a21abc9b306ee12241ab43a58b96080a139c6050da6033637980cd0df5037e13984fa819b033406f439f804e17d2075c73b0c6e03aa06fc8b30b96037c09242438a761bf20a4c149048503ae39180ea872f136c4534173812605ca148cd6305210e4e452866a86fb1d6c68043799aca0a421a6c6050da619c4198812486970f74185433b88f213e212fc6050b9508ee11d825e867326ac35287230d5d0cde2fd88ac8113123404441ab934a21240d543318d021a0c4df432d829a0882191cd01061f345c14942ff859a0bfa186c9ab02a61d0217fc48908c102c61f280b0835f2fac0d78bec84ef15c43c6878b04ed0b7e26b8bea85b32594385417797d605dc5f64013802e004c3f642d5838a004c2b942c58022003c3be425b8b6a096a0fdc1fb04b5095e0fd85b68293052412b423b829208ea15bc8c10b9d0a564608d3e8527230469e421f843e23220e6c1cd11910a3e5fb88c2851b03f4209418384ca1fd2050c0a1080d01ce03989b280ef060c03b428b8fae1c5a144c6ab0bed) (ReplayFast.packedGroup 6 0x36fc13741918a8e25ac0c8426f9a8a14920e0c1cd088e18241878cdf0d41063e2f781c0802703ac4d582590b6205840c7801283eb03ac4d589af0276079c0f941c191fe10ba0cfc8490f220b8a06ac06f019e03ac2d681cd088e136c614800b18aa182412d845507b635bc6df8705134a14ec4d7813b03ce120c0048df912f201c46a285251bce37a40f488cd0b92149c271867901a904ee07589ab0b6a26b2036c2c1038201b4233408f8912106c123837705760b5409d83c308d101b61a48477058201b404782f905e1053e47f84fc8227107c1ae406f81d626ac4d7806f07060e0415489ac80df044c43689b1058203ac4d589af12fa26b4173806f069208d413081f504dd044e07589ab0ba6127424f89af13620b0423b89ad05ce01bc1a4823500820ac4019826105de0fe40cf814f02260182004c749109600222e9c0eb136226ac4d781570b6a26b20aec16502b91746131885686bb08341ae45b5838e07142da40d58fde25e44bd84e30b9e03522d6c14d16a112ee2d385ad0df90f366fc84ba834310340d083cc8783022c3eb84c5078106462fe81910d3e0ec2130c2611359070623b81c08b9f1ce43a489be87831c341e045b1935605840e287808abb20e4397879289e31c0c278435188020d42154c02d13620aa42ae411d824e0472130c033056209820b3c6e902cd14962ea8069057214922d7c5f30ade0db46e945439b8e150a12ecd6304b915be3b685f08a871db46f044eb9aa635a2260cd510bb5103e6a88d688017002c2d843fd801616ba13dce2f0c15040671783fc81a738bc0694055904e0404414400d801a01520eac56f03a9065613d89b281e3054c0ca409f8d3a03c2042c543136502060408085013d0dd61ba840e84ef251c13b4021804226ba131c27d098108a61318228805b003401641b5836a26ba13ec24904f9059e0b38606852713ac2e98292804726b411a80228b7b093c17243ed8d520fb22dcc9b305820fea2dac02d04b116ae25382bc8b4b091c6e942bd86aa099415e45918b2a068a2c3c91304bd1326248848706621322041c083062e0c1a037c02d13620d241608259024e01ba0ccc29b03320482010c239004115fe06282b4832b07cc01b819484871c1412145258fa238bc292443b935e0d8421d85a48abf26b401b8349046a157c50d88868afb0d6c41443bb936617142e183ba8ae300e432340ef81de143a265cbe1099514b64d889ad05de14b418242958b460a5216cc7c9036103c64a382d880b726b420089b108ee08d4078885100b5157608e82e793620d2403682e6836b0df40da42bf99ce0afa2a9c59101dd150e24483770ab10afe27082be8a3f0e0c42945178e4a154a177c9b1046a11dc17742e7936208d423b82e68a2b18c444a40c981fa032409245098f3224fa149c5d107ea176403e41b5861e1c9c14941af97d62fb40d781b5036506660cc804100c113ce2238c150825133e67384ce88a30dec25c444f85820dec228844e88db071c3aa440788ee11b21f7c79d0f321182004c97b122200221c3c3870f650f862448406875326b415989ae86e709241f08bc686972f6427942bf852633d467e411d805a04720eac78d03a90aae4d682ab057d0a164d682ab04620a12088c11106e502ce4d9848d016507b60df81ec866f12941bd83ee855b26bc156834f054d075e09685ef08ee075a147c5090afa0d2a031c8ad066e018a124c2490c0e0a3c406822086a30ea41a8450f9352136c42b442f824a18c421744cb8c0e1ba21ddc4cb0776147a190c5830dd10c6e310831b0642066a27dc4e30ced0ebe4d4853512aa0eba02dc867009e016a279c14d17c20a3c1f08bc706590f662d583d883f7002c26385af088e07ea0b3c14d02cd0a4e68c8292852b346414a42878eb60a1a270c75b1a0513563998286899f1ccc681421f843e308a0e6c1cd1841131e0e68c228017073400544c189e6150a1c3c4f30afd09f62798c1e8493092413e429984920a6213dc97d070d09e613c827a8973099c2ae441186ea104212cc35309f5017602e825885871e94161447b8f3213520f6c1ed10e909c613889aa88f3098c25c42e585820b92016c2690059117e246850e868f14544d9414b868e052a00ec2390039116e4808979107e1302093c161024d114e42f82fa889b304c34843d98b5e0f620fdc60903f50f661ec81fa829b053414c44479852136c2da42bf8462133a0cac401032908a615f82288767140c3e541ad90da139a0d4c7d711ed069e0d681a7035218f21d3c72909c50c0e4d4853508f50b1e27083a6817726a439685350cb61b7428b40ad815a02ea13dc29b04f6013a129c87310da0b1a126c253136507b6226878283bf1ebc3bf89b281bf269422d81df01be1d0c4d481bf08ba111c34f878d0f161f5c0f68241135a070c2ff824d0de604b4497840100760e8a06fc9a508b6151c1ee89a901be117c229845d0d3e25f43c6878b0fae07b41208531135a070c181882308020d840968479098e26c20efc9ab1302077c1d9445b934a15043d689a50ad21a7c33189a887670ecc4d440df88ba037c4d688190f1e26a422d8355057a13544d8441d823a00bc20e449b90ba126a26ac97d068112d613381650ab90e4e44e83928947161c2c544879ab21fc46ad445599ea26bc14385cd09aa1cca0dac1b50639)) (q (ReplayFast.packedGroup 6 0x9c602985f304320524069844b047102662f6806904321f4404c814884df17b4034821903a31f4411d809990ee08e4069405d80ba0b1c67481d08123024404c414d8696053426541019be60402130cdf3079908fe6f984b2847337c41e6423199d2138210ccdf904f5085e6fc836a841b0f6c2604205856e1752100c27d09a507de2d18d3a838312940e041a1834226a200bc4f11351003e1908016801b003c00641bb837617a2019c901006507d64be8500804f092c285802710921d0c2b485470b12151428285810ac905f64d8895502f9044625484a5022102ee4d4872d107614d43ce87970f360fbc286869f017507061c281c080cb26c44aa879700c903be6098b3d178e092460e80ef135102ee19780bb0bce05c2063c0b5018d069639681a483e31d541ba41eb82e2079e276865a83c319e433e84fa82cf059c01841c184ce0f920d2c67b09de1612068cc2909b603420d0c52f0e9d01066098040833f1a2428b41578a76055a0cdc2c1038e093c30d823f0c5106460fe8062831f092c23a41879a8a0c6403441858e86258434e86050a8e20f412f87030a7d059629a821681df2cf4077416385e626ca0b0c9b30f322524436852081df03bc3d9415d84fa30c2091c633024504764d9894708a5026604c869d0239055e29785bf0d29055622f8138827b379c149838f07220cfa077c0ef09d207845e385d082771a744b181550ded049e609841280eb351418c8074823b18143a183ec822326ac39d827081e314a41b440d980b2232c0f5805881ab054c132804701720362066c6050e860eca060c4a506f612d205ec7430c0a0d9c28180cc814b14f41da408f8d1a0862046c1c3105901be01c817480db0e9442640418b06191402040618bf604f2020cb3d070d00c614c8372800b00144d9886d135e00c4016855f136100c6002897d136500b64a4869d12c61422009ccdf0645002e4d987a512fa21b42114005935a26bc07589ab0016054c0f98041093a127c0788401099a00b400980a500ce109c018829b0636061c0c28239046200141e8819b069e0a7a020c9ad01d626ac00581f300f226bc2da802d03ce029412c401380f20962005c0eb0016022c03789a504d61f5c4d581bf0d920104254801310de244c3fb401381d6002c03789ab037e1b2404589a504d61f5c02084a9098a18740098438808303ac005806f08f626ac0df848d040a1e042d88163056a119a005c06f08f6002a019c9790ab9002e07589ab135e002c0b284a508a226b2005c06f001612a44d2826b01161f5c019886f12261fda019c06f001612a44d2826b01161f5c262861d0872004e3a18605122615e428286490ce9002e67a8df9135e03ac2d684db1852002c03789a518aa26ac135813b0026024c04883a9078226b4000802d00a2023c6b78dd318260734223860904b611540a78dbf006602942bd838d0c3604742d881570f520764188820d040234bc239846f07b6018402081571a5e03ac62a85ad039a111c304830f19be1a82020c525011a3512019c0eb0b5a26ac0168c13039a111c26d8c2900163154304825b08aa023c6e980511ade2694001809119ea079c03681f703e234bc1ed80411ab2356c05e8211064e049c15a8467090a00cc1df4041818226ac0f881f7005a379c6f483cf10020f5403382590b6208341e9834509fe0102060c0c1039a111c30483a9061e337c35040c18a4a01c46a2408d90921ffa030c4ff079e200420b834500830c741a78110806713fc1ff81a0802726b4019886f000226bc09d808b00de269413587d7001233d46fc80eb0b5a136c614800b18aa26ac01682b300a2023c6b78dd318260734223860904b6115400980970bd60fd40308dbf011a02942bd838d0c361d5c2d881570f52064410682011a5e11fc2398d4507b603043cb8d5b0922121c2b5863d0082051c20682fd065e1ed43d88551105e07f421d40c18a4a0c3c66f86a0811b03ac4d7813b03ce03ac4d581f280c317ac04b886f12aa23fc3b28514802703ac4d789ab005a00cc0008061014a0e34009812880c303ac62a85ad135e04ec4d5802d182607342238609056633d40368d2f00c20c3c66f86a080c303ac2d689af027626ac0168c13039a111c26d8c2900163154304825b08aa01b469783db134a01bc019886f0f2e022c13587d707ce04940468d450a7601846df80cf011e374c0288d6f010e00246fc85251bce37a40f488cd01aa10d43fb883510720b5c44d889f0b9e190a046c797109225ac3bb82ea80c321bc3cb808b04d61f5c07589ab0bde255447f8765011a2254450889d114a05741d84033935a03ac4d589af00a235bc159813b00de2694135861d025e023c6e984c501161f5c67a8df90b5a136c614800b18aa304c0e684470c12096c22a81f5014a096430d81610b62055c3d4820d040234bc239846f07b613fc0e0818f012e0fd40198913093500ce6df81911a8a149405e856b0c7a0ffc0208033081a06943688061072a0304130418f81d631544d285ad19ea01bc135861d135e0acc60989ab03ea04ec09780a50c36055c69781c1039a111c26d8c290016182412d845507b61ea423f80511ade023c6e98df9019e063c4d280eb135601bc135861d025e26bc0fa80a50276186c3d4847f0a66004c096872d065d063e1fa8125033e21740c7419f833e) (ReplayFast.packedGroup 6 0xe7403787fc811336fc67a89ad135e0acc66f8b3d05322f1c12484c707fa095c2e682010c121a84187820d0572304c07782ed085a353420787d10ade08640a480d30472150c3de84990dce07fc307819901b501be2aa8328807726ac00a84a7136220ec254856910521e2c3c687bf108a212c026809b012e024c038849d093e14d4037803b090607bc18481b9041e170c27b84f906ca10a410984370a92253c27287fd028e0c7a01dc9b11356005425380711a8a34bc2548569107633d44d689af0566337c62a8b3d05322f1c12484c707fa095c2e6874716a2080430486a1061e08346b7804d012601bc6df82b910521e3c01d82510f1a1d7404b83f50bf6244c04c87d10ade08640a480d3047221dc6e980890c660f2a044c9af048e06ec044825902b200bc3238685053a10c204ccd2f081e353421680ef05d901be4d884a90ad220ec414878d05a9013600a84a91356129c4d880711a8a35bc24e849f18aa01343cc879b0f2e070c67a89ad135e0acc66f8b3d05322f1c12484c707fa095c2e689b1107615a43a385351a5e2d4412882010c121a84187820d00de244c1cf406f9b7e0ae40378d2f19ea26b44d782b319be2cf414c8bc70492131c1fe82570b9a080430486a1061e083415c89b106da0ddc60980ef05da10b46a6840f0fa215bc10c814901a608e42a187bd093235640ff83c50c1e06bc09980da80df374c03784830156190406783f5013101be4d684011a5e26c406180cf034e07642e0812b00de128a061cb3d05322f1c12484c707fa095c2e6874704021824350830f041a0ae403487d110ee17cc10c814901a6098437187bd1a9a10b407782ec809b26c44d58015094e20ec254856910521e3c67a89ad135e0acc66f8c55167a0a645e38249098e0ff412b85cd00e235146b787470a6a34bc5a8825104021824350830f041a03146df82b9007604f400a89b11356129c25480710ad220ec414878f018a00ec6a28d2f19ea26b44d782b319be315459e8299178e092426383fd04ae17343a38b5104021824350830f041a35bc6df82b904a21efc422884b0802127424f853509061cc4394807d009a374c2f682190292034c11c88770fa201a406784c9034e07642e0850301861474095806e827b02ac32080cf07ea01a43e8856f0432052406982390a861ef40588d4c821b170428184a3016a19d206ec91310ba012c44188b081b70a7c08540b1885a03bc176403b935e12a44d8875d135a100441d8535129200ec221845908ae14dc0588555009e124c09f81b6809b351469789ad0566337c62a8b3d05322f1c12484c707fa095c2e6820d1356129c6b78dbf057212a44d8875d0802123412383770376022412c8159009a03bc0ec82ed00d210b43e88d4d0ade1ef42a18239042e0524069803b088611642aa884306a103164d889ab002a129c2548569107620a43c682d4802b00544d8802d00e202cc4d54015802a1cb4312848d135606fc48989b10a6a15a40628569002a1cb431289ab037e244c4d8825302ca194c37740c5907600cc0dc81650c9e194c377887310da0b2416980fd0a6e02fc24a8059021a212c2ce859909861c0200dc0d9116500562b482a7136220ec4d581bf01b6123423381df19ea02fc422884b06c20b4416787a1135a26bc1598d6f167a0a645e38249098e0ff46a280151ba61d1c6978c5516a20944100860904b6115400d89b1107626ac0df80db091a119c0ef89130a6a21742c780650dde00fc0e1401b9b7e09bc06e830d018a15fc241835301de00bc38881b90c8206d410a85c707ea083415c85ed043208ec069823910ee1f4403486e70ad6006c0cc40dd978e2cf414c8249098e1d1c5a8820107fa3154304825b136220ec23381df08aa33d405f8845109635bc6e985351a5e2f6406e89530592253c09e85b3095e304c0da82c7041a159c15c81d081bb2f6459e82990492131c3a38b5104020ff4304825b136220ec22a8cf5017e21144258d6f1ba614d407e8cdf167a0a6412484c70e8e2d4410086091a5e26c4350830f041a0ae415680970caa033c398872900fa03720e8c42d0bda353410c840f03a10ab614c8249098e080430486a1061e0fd40bb85ed095e0864176823b085a034c6a68239081e1dba137c9ad080226c441d8d450a6a34bc04985c101560cfc66f87310e5204ac350807d03b209ba153c0db016626aa104c8190f3620743cf40dd967a0a6412484c70e8e2d4410083fd0c12096c26a83e3057217b410c823b01a608e443b87d100d20c3c67a86a081b711ec4d84015802a036c4d88071016626aa06dc015136200b64a4886d073225f42dd86a701b900562b4848b135606fc4d88535005a005439682b7107606e4407837705920b4c17f80fd0b3a16642bb8124802b26ac0df802d0022122c4d889ad135e091c104883b06ee119c0dd846905920b4c17f82d106a61be41b087a1054e005406d82ad06650b5612583ca805b25f44d8886d0059082620c8208855f054c5ec420984120ee2153c9af08160abc15342bb894e0cd405c80b70712118215bc72d07d10aa635481250bf21bfa0bfc48908ce021434f817e853f2f64163426f87c609ba14dc6a1061e01a412a85ed043208ec069823910ee0a446a68983085a3154224426f85720c3c137427d85be06cc189866484f7133c14a8cf505d9))) (q (q (ReplayFast.packedGroup 6 0x10ac0b6811f0dde0f9c324805901b214aa000c015015e35143a18605122634bc4d88c5513562cf414c89ad178e092426381fb09e618240008799003612a42538d6f19be15a441d826b0f2e13540e189af19ea04341cf82b30d4236fc187820d057200e40068505085612c431a83f5007e0264067400d935a100413581c30ad21d0c30289130cd219d40ce8153019217142e1800c8037000400a8743136226ac00d80210f2e070c0158505085601340b6403f935a0acc5e38d4518aa2cf403487d10ade08640a480d30472150c3de8d4d16a2094405840398dde23bc3c6842a8057070c4d68401001215a43a18605122614d426186690cea06740a986810192171400684e50dde010c0ea842a80431a6c02f401b936200043ce879918aa2cf45e38249002a0a6426384f30c1207ec0578d450e86181461489131a5e26ac4d68569107609ac3cb81c3021a033c00d8505085609044d78cf508aa08246df82b300de06d41f18d6f00d20ae43e8803b0f7a35342168cdf05d9006e4d6840104d6070c2b487430c0a244c29a86690cea06740a980c90b8a170c4d7800d0dde10ac0978088801b002429a810709ca010c01c81d5022a12c436580768003005448989b1135600fc01580010952129c3ec884b108a03142b4883b009620a43c581c28003005401587030136025c04980af0e86181448989b10a6a26ac4d685691076002420080db135a26ac00a803f005610044d8883b0ad204ec3a185350186008431d81c30002006c283859303720cfc0948611001a093c0f1401b802a02bc6a28d2f167a0a6462a8bc7049207ec26384f30c12115467a8c29005604ec4d7803f0042070c032806f036a08346df80010c661f5c31c842b0c7626ac3a180c3001226c441d85690136136c3028913135a006c4d68401107615a429a8595084206e419f8039090604a4323861100c2062432c401b906625e406e80d5049e054409c8489003613d206ec9ad135e0acc67a86db178e244c62a8b3d17b219ac11084c900d2304c12a858310d2159c2168d4d052200ec12e810b0c1d036e05f8845018a012c31c86330c760f2c4bc80db0b2a036437a86fd12ba0cc43358281025a1ae435e861902ca14dc19487fd0676083a06dc9ad080220ec29a81b9067e0324394812d0d0a10cc14040c9907606e425184830ae1031642285690e061d0c30285a70b3212ec37a81b90d7225743988729066226fc4628280809726b420087030e86181429a86690cea130c0ce815301c21a042728043092a00e439884210662257437a4021935600543a180af005604ec01f80c3135a100459e829918aa2f1c12481fb098e13cc304845519ea00244d8883b0ad21c0c04d8097012635143028c29122614d4697804b00de06d410680210a0a10ac377809912f2164c20481b90072120c10784b712120e5c08c811b118a1a0c1a6859b050100864d88535107600fc0258dbf135e0d5416689ad08020acc67a80090ad2024c04b83f502862cf45e382491a8a1d0c26d8605122619a433a84c3033a054c01080d501c203a4609869101121bbc042810f099203144d8883b0a6a34bc01c8cdf0c8e0a6c2418dd302fe06e2062c4a306121c042cb895d02420f8445940c38392055204cc08511d617943eb4089935a1004439842b08f207541278463008502161ef88608097163c025404d8bca0f7a015c015007e1d0c3028913136214d44d5802b0952129c3ec8569107620a43c6878b0fae10ac0e184b107be043431a812501fa1b143618591037100ae00a803f18aa2cf45e382490532131c279860903f602bc6a287430c0a30a469789b1135626b423d8009135e33d422a82b3005636fc02689ad08020acc4d8883b0ad2244c29a80950b82140c055810d0946120c31d81c3007202d40bc8897000219ac0c5818d0312196430884711ade211421d85a504dd013606783e300de06d40348255011226c4067802b1b7e26b44d782b319ea11ec41d80af1a8a14d469782cd009a04941fa80fd08fe02146e985ed043208ec069823910ee0a446a6842d19be0bb2044cd6f0fa200ec3de8d4d085a337c176406f967a2f1c12484db18aa215c6098690809b1d0c31a88470d3e0542015c009136220ec2b4803f0e861814489853510ba2554032802b08fa03f40e1897900b2163408681b9074e049201dc5430b5e086411d803581a608e4130836d1ba61b8a015c03f136214d442e895502fa092c120879f01fa028c0154015936226ac00a84a9094e15a441d803503ce00ec3cd87970c3900ee4d8883b0ad2203c29a87b900661efc425859d0b3200ec04d8576807726c429a87b90b3216742e282b70c4a244c064894f06de181433a40359356005425389b100761e5c3cd81c303be1e6462a804d0126025c1fa86db02862f1c03884a90ad235146b7849d093e06fc3a38d2f167a2d44128806f1a5e33d44d689af0566337c62a8b3d05322f1c12484c707fa095c2e68b5104021824350830f041a094420089b11356120c04c87d1052e00d4489839e806b36fc2b782190292034c11c8543182603bc176842d1a9a1ef424c81a70ad6183c01a810b02f20abc163406f837205942e385c5007202244d684010bf6026c04b8093135e244c4d8853510ba255445f859f0096139c447820f092e13dc10d83650406037445b83570212) (ReplayFast.packedGroup 6 0x53c6df8cf505da173421683e30572006c0c382bf0c1213cc03788710a221fdc1c180478ca61e3c3eb89ad026203c402f82588087022c2b4883b03ce0f2a020c9a50002001c4d68235001e2614030400f934a1d1c5a884db18aa2cf45e3800f10ae304c131400f99be26943a38b51167a0a640b384c7178e08041fe8c550c12096c1438001063235140078d3107c626b44d782b31356011c2db8dd3000e129c6b7898504f6061c3e8829700861ef46a6842d19ea0bb2007c9a50e8e2d4459e829902ce131c5e3820107fa3154304825b050e01044d58153135a26bc1598001008e16dc6e98007094e127424f8985063235140048cf506fa081402a8d6f0002003c6df8cdf057209ec2f68187011101562b48de71bd207a446788d1119a0f5402c81b9019205140734041935e2f1c00082c1134a1d1c5a884db18aa2cf402a885702ba30a424680830081015600389851356129c00080470b6e33d44d689af0566374c4d2874716a22cf414c8167098e2f1c10083fd18aa182412d8d6f063235141438055134a1d1c5a88b3d0532059c2638bc704020ff462a860904b60a1c3a18bd9135a26bc15989ab0002011c2db8dd3000e129c6b7898505820c646a280090ad2003c6df8cdf19ea1a8413d82ed040a061c15c87d1003621dc0fb85af0216086403a80d30472379c6f481e9119e0f5c46888cd00b205040dc83ad01ce30a4422848d0106199440040559a620f8c0da81870fa20a5c02187bd1a9a10b466f82ec808f26ac00384a7130a26942b484bd08ae26bc23d886d135a10040008477046a0b0448981ad013a0e8c027812d0a5a021407b86330fae15f2020c9a50ad21d1c5a88b3d17b21d0c13e84ae801f217427382d4800f26944d780a51ba626b420080070e5a00fc0008477046a0acc18c8d45167a0a645a8874702ce131c1fe80090ad231544d58913029e18143a1862500a636fc28f86ef03062404329864b1ade337c0b2867504ae34c42818cf50b9a0f8c15c800f024e1824350830f030e1f4443b85f3043201d40698239052612fc1fa400f92fa0182003c9a5135e02946e9874716a22cf414c8167098e2f1c10083fd18aa182412d8251135a10040008477046a0acc18c8d450ad2136c4d589130c0a1d0c00380571852057442b828700aa35bc0208dbf0a3e014c047804712da220442388b303fa33d41be8205057201cc1fa85ed043201d40698c130472003c43b88690fa2159c03d404782a611dc02b89a50e8626b4200814b007e0b041b8846702261a7c0e3802b06a61074017804703a615cc0bc8613060e065c0c6839107ba068c111870906b213fa047cbd9008236fc4d689ab000226bc4d280a5000e01546b7874716a22cf414c8167098e2f1c10083fd18aa182412d84db08ee015c614815d10ae0a1c48982b306323514047896d108e097c0bb83ad046233d4102856705720a540c387d1001a1ef46a6810b03ed023e00089ad046a11dc20080410a3e36fc4d589af134a029400380551ade1d1c5a88b3d0532059c2638bc704020ff462a860904b6136c02b8c2902ba215c14387430c0a244c6e98251007e0acc16083191a8a119c609869f038e00ac007824306a61e8401788690462081415c804507ea17b410c807501a608e443b87d1030e0a5467a856680f70a540c34073935a100411a82c1134a000c2e085030ce60d841478317060a0d8c03d40538e8611dc16089ad0f9e07e4015845f025e09fa022c9ad080226942b480030b8219cc047828506c203240bd812b008901064d689ab000226bc4d280a5000e01546b7874716a22cf414c8167098e2f1c10083fd18aa182412d84db08ee015c614815d10ae0a1c6e9825105660c646a2844b19ea0df41028cdf05da0a540c387d1052e17b410c807501a608e402987bd1a9a07dc085804110d1015613282bd016e02e40cd8072800f26943a18605122626b4200803f000211dc11a82c10ad226ac436897d12c612f4048809d04be22cc28f8183000e076c04c81250ce62014086400792fa06b425e869d0e86244c4d68401001215a431d863303860d6c3eb85231052015438c8105107e06c44a08701137e1b2c0e580e70902067c00340a5935a00fc00082c1135616f424482e50b6e04bc13481f901be12f44d580010b6e25f423d89ad080211dc11a8377078e122412382c1031e1e7c427852d05061eac195855a813b25f40d6818e80ef15bc2a18076813721b44d289130e8605cc0c24097934a09142828240812701a42f680898fa20222030c519080621b44898519035a1fdc48088fb00c1022643b8077843208e40698075847626140a4401b9b7e0c646a28075003501862b4878b0f1e1cb41a1835b0d561f5c29481350b8a170c030406f90e621b44d981bf10e101862128225026d017e07b862a809b25f443687ab0f5a20643cf404384e2010a025c9a50b7e0292021cdbf002900fe1c082cf08f100ee2b482ca8073022c41d817103ce187201ac9b1107614d43cd853701fa1cb429a869b006a17ac38186d4806b20ec2b6835f045d006e6a6801a805707140e38258804301fc13980cb096202742c540018002269200dc7bd002b150c2d78219006a0522006cdbf007500064d880011366252443682fa8003244c4d8860500021894396808b0ad220ec1358009006606e40b287d703ce)) (q (ReplayFast.packedGroup 6 0x83a003c9a9134a00940008003136625f43a18605012204744d6869d135e258c0b089b1046a0fcc25e886d0a620fac489802103ea205c1a3804f0a9a20b403f85750466001c2b04025934a1d0c30289a9000626cc04883390d3a26bc4b1800102b612f44d6886d06ea244c03f8021936625f4319863902c500764a1845a802f08d4289801d0a720e82007c69d000226b41f581c303ba11aa003c9b30f5a1eac0e1886d000e0d6c35582dd087e20da003c9b310da251c09189b30d560fc2001c001135a26a400180eb135603044d740039352000408889a9001e181410e802100521a7c0df800308fe005c4b68a210912001c4d780251352244c3028705005e025406689a4805f1aa42e580531349009637d87431349005e00780210052000c4d4821d135a00040e38913037e1a7c1bd801705820dc42508929135e00fc0f880bd1349005e23f89ad00020dec4d4821d038e0714170869f0e5a26c441d85350176252400b8559059e0ad4236812f0a9e08dc04580250d3e06f44d240258fae00e4012842b0e25001e4d6800106f626a410e81c7038a0b8431289130d3e181439689b1107614d400b8007005e11b42a78237011600c42a4802501f203fa017c9a90a6a26b400083f30c0a08ac1d580e5044e1c140c8402580762692001c9ad00020fcc1bd89a9043a071c0e282e10c4a244c34f86050e5a12b4017896d1442122421e802503ae08d4433848f065e072c29a852905d215d417b831700060e2c1b18063025e22cc07a861c805f1a7c4d4872d095a26b400083f306f608740e386251226181401781d7058211dc4338371065e258c18181cb05d20c5c1b189af007e07c443688b2805f18144d4872d136220ec29a80bb000e0a32014c00100420dec00789a9043a00bc4b6848d14421224489802908fe135c2208929017a2692014c9ad00020fcc1bd89af04ce18944d48a210e5a00940eb8477046a123c19781cb0a6a0ba42ba82f505ee0ac401482a4805f26b4000837b001e26a410e86050e5a113c4d8883b0a6a02ec16486f901fa26bc13389130c4a153c003816b02d21aa415a87f308cd00964d489130c0a1cb44d88035107614d4003802f13521cb44d88535065e179c41d848912da1f742e580e3004a07ac258403190761e5c0f5816c805f21bc01c402593621e5c07687868043003c4d486050e5a008434f81a1004a25b4244885d005d00964d4800f075e26c40008025128e16e2012c9a9001e1cb401083af136217bc10e89ad065e14a44d7802510e618fc11486cc804b26a400783af136200844d7821d000216e434f8001135a071c4d4872d03420ebc4d8860508ba258c11481f1005d00864d48021001e1814012896d091200c40f2887313522694423802e8063009442e800f135212244b6872d0bde0cbc2978605005f189448988ff034a0a82012c00f075e26c422780008043003c1d789b1135208740f68000801f26a407589ab005e26bc4d480310002056c4d683f704ce0cdc1bd811112261224510848d12da18144d285690e86211c007847700a613643ee88b304be05bc0fe8072801f1d0c2b48605000204444d8883b0a6a009411b800f10de1e2c07987130616135c0b786fb0d8202aa007c6050e861bd42a0800f0fb6070c2158020806326a4489802f091212344b6860509be16a44d288bf01f600242b48743108e01643188503072602d434383bd094500be4d480eb000226a408889ad135e099c1bd8913007e18144d5815b038200c416083fb08ee07b40fc840712c626940178587108e1d0c09d8045024900c600089a90222011c1bd89af135a26ac0ad83f704ce0cdc4d88025046e11ec29a883b1a5e07046e98b3d0532304c0e680310826315430483d9122600fc6df82b30c0a136c5ec8bc7044235144d28b510e8e00242b4874304d603bc143804b059a1e746b7830b017e175c4a9894f19ea211434f81bf0b6606d41218c2901a2017410681f70c1e0ae46a6849909d60de42a186e30be6040411d80d3047e37b41fa807d0e5202aa025c237107600041bd89ad07ee093423384650736064c390879703a61f6c283815e808f26a40238001022226942dc818f097a021c0074047935226c403289a5008709ac00782408083053410f4001800226a2013c5530a1d003e489808c800303ac0004007815a031c3374001800e00044d5800f12fa16dc020400f800e000400789ab004e16dc020c9a50a8e2124285896b0ad2244c0408743009619cc06b842b0962097c1544027935e002c16089ad134a21242b4847b0f4a0cf4177805b06ee026a007c007001e25e4013400f800e000400789aa804f21744d285471092142c4b580090ad2025c26e804b0eee081c2d0400f813e21744d28547001615a44d68913135e0c943a1845f004e06ac15d85aa800f001c4d289ad0802003a00dc2d90945003e4d989630d3a21b44be851b0f560bec25e8569135a244c0d68091038602143cf8289025a1b14363880704ee02ac12f8124800f315426d801b10ae2694003800f135e2cf45a8874702ce00044d5804100de30a42264041800226b411a814f08ee100428f891301161cb44c28511008e1fda00dcb3d05322d444d2874702ce131c1fe8c5519be095c00389851356129c00780431a6226b402089af0566022c3968d6f140e000418c8d451226) (q (ReplayFast.packedGroup 5 0xf2a008c9b3037e0ddc2688011014e006a00acc13001626c44d6800d000a1b6c4d78cf517b22d44020834b0566006436f81171a8a033c6df8d2f18aa35bc20983d90c120a1c1f182b9036a01a43e880770f7a35342168cdf05d900364d8800d00e22692006c00517b200245e3800d1826073c1368c55004e0cb45a8400d982626b400489b3000a002c6df89a5001a001c62a8bd9178e073c136821f082618241ec8287135e0acc24e849f1a8a26c41358401006e07cc6978d6f1226337c15f820d057233d4176842d1a9a13ac3e880150f7a069c26681750c7604b40018084801b00140048bc7135a01e40058c551366304c4d782b3007e2d441c6801b1b7e35bc6a28d2f17b2073c136821f07b2104c304828709b60cb4614858310d208c4187820d057235146978d6f19ea159c2168d4d09d61f4400684990216183a00dc9b3037e123415182d108cd005e6e98d451b7e35bc00c801f0dbe045c1088092801300144d889a500160024003801c801326cc00d848d037e00144d289b108ce077c13587430066189448986050116000c004801708621f5c1f3820b03c2055a00ec6250116003a00dc00513622694005826b0e8600cc31289130c0a022c001882d00120b6c00b84310fae158c0b683e703c2082c3548533108e14ec2a5895d0b91005e489862504d620b430e400f922609ac0018860801726cc1bd89ad001626cc16089af045226cc25283f300460f22005c9af136626c4007800b02b5003e4d68005122600fc03c838d080a2694097800f11d218cc473883b0d45002e4d789ad1366001448986250015003e2ab82c48017181401f83f3094a07cc01b8103062208f433885070cfe0b140c0802b02521a2a003c4a912fa26ca001c26b105a10aa000c0011352002c00140019352000c00080af1349000600381ed0001001e4d489a5000626c40578071005a02ca001c9a5000626cc4d4800712fa11ec4d8872d000626cc25e869d12c615a4436801d032a0024045862f0602205440b84ed003617142e183bb0d76242c0d440079352269400380170002000c4d989ad135e099c436897d082a0edc00080031366258c1a387ab0d3a26bc0b089b1102e047440a82fb135a08d41f984bd04ce0fac0078853009e047c145803d0aea04bc050827900d609d200bc003136626a419c869d135e258c0b089b1134a001c4d6800104ce21b44be8415076e08b40ad841109720dfc0c18009000626cc4b183470f560bec4a1869d135e05844d88817023a20544d6823500020fcc25e85690c0a1d0c48985870a620084459806d01b2005c3bd804910a20c5416180f706c20434251882b0146) (ReplayFast.packedGroup 3 0x4d4800301d600044d54003800603ac4d540038006001400384a7095626cc4368963009a0d1a002c9af0006001402889ac800b26cc4d6800301520af423d89b08007000c4be89af0abe26c43cc8340800703ac001855f135d000e00280031362269403280428007269400180711361000e26d8c55002a215c004800d134a00144d8826b135a100403c81f3001626cc5ec8913135e0acc01f8cf516a20d2c0208c130d22004c6148011000e0064001800f11d602143c7844505561e8403381b2802735144d886db0dbe033c6df8d2f18aa35bc20983d90c1217341f182b90026005a00cc6390c66))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88008005000008080002000000000000020008000000010200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88008005000008080002000000000000020008000000010200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88008005000008080002000000000000020008000000010200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 87, 101, 157, 175, 183, 204, 206, 219, 231, 235] 0x88008005000008080002000000000000020008000000010200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
