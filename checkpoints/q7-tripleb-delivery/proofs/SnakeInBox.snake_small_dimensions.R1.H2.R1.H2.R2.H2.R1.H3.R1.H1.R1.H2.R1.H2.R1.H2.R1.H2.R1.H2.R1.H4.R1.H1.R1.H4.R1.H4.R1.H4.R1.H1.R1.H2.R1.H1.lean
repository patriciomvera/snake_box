import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde1a433827) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xee19c2b847)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23bc758af)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd85a9248)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d639c718a3)) (.fork (leaf 0x10a16f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb956b236)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc70881)) (.fork (leaf 0x1a22c448889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf05d9256)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c23646a899)) (.fork (leaf 0xe21b43582d) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19623445883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1d439835) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x120890)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xde13c1780f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be35c63857)) (.fork (leaf 0xe21a433829) (leaf 0x110619268))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c22844e899) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x20220438841) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdedb624c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1e61dc39863) (leaf 0x12c651278))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11e88c)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2744a815) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xf8dea25a)) (leaf 0x1151cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xde1ac3382f) (leaf 0x138840))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb155b2b4)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1298a2)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd159b244)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2844e88d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x131832)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 20 6 (by decide))⟩,(bitC h 36 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ce19c31847) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1b235c2c857)) (.fork (leaf 0x14227c4e899) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021fc3d83f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdbdb035e)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3a4728a5)) (.fork (leaf 0xee1d439863) (leaf 0x128649276))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x11d80a)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x5d03a)) (.fork (leaf 0x13a2644a893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf45e1258)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1fa3746a89d)) (.fork (leaf 0xe21bc35867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc6a8d3)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13a2344580d) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe65c5388)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf21dc39857) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xcd593242)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xba16c0e81b)) (.fork (leaf 0x17627c4d893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x1025fd260)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61bc35863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16629c51883) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e638c59873)) (.fork (leaf 0x13224444809) (leaf 0x144858))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe0dba372)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x11f88e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1322240c809)) (.fork (leaf 0x13225c4a889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xfbdf03de)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce394718a3)) (.fork (leaf 0xde19c2782f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb5563234)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x12223c46889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xecdd2254)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021e43a839) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd4da2246)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10760740c)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be3646b8c7)) (.fork (leaf 0xde19c31847) (leaf 0x10c611266))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xea1cc2a853)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1021f43d875) (leaf 0x1428d4))) (.fork (.fork (leaf 0xae15429843) (leaf 0x12581a)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021c437831) (leaf 0x126645274))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbc5712e0)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7)) (.fork (leaf 0x16626c49883) (leaf 0x1498e2))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xf25dd256)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23646a859)) (.fork (leaf 0x1da1b43584d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1a233c668cb)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x128820)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1d42a835) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xcb58f240)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13e2744d81b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ba3544e895)) (.fork (leaf 0x14227448821) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x18622c41803) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xdfdb836e)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1e61cc31853) (leaf 0x13d84a))) (.fork (.fork (leaf 0xda17426845) (leaf 0xc3d802fe)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x12620c09803)) (.fork (leaf 0x16e27c4b893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfadee25c)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xde1ac2782f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb355f2bc)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xeadce252)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd2d9e33a)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ba2f44e895) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x105e04406)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ce1bc33827) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023e440879)) (.fork (leaf 0x14227c4e821) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de39c5786f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdcdb2362)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1da394628a5)) (.fork (leaf 0x1e61d439863) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc05792f0)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x79072)) (.fork (leaf 0x16a2744c895) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12d8aa)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c237c6789f)) (.fork (leaf 0xe21bc3382f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc728e3)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15e2444788b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe75c738c)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d239454869)) (.fork (leaf 0xfe1dc39837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xcf597242)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1422741081d)) (.fork (leaf 0x17a2744d895) (leaf 0x14e86c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1035ff260)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b235c64859)) (.fork (leaf 0x1d61ac3182b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19226444809) (leaf 0x148689510))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc758730c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1422644a889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12f82e)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e6394718c3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x102145) (leaf 0x11b806)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023f4768bd)) (.fork (leaf 0x16224446889) (leaf 0x148860))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xee5d53a8)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd65a5348)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x20230440841)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10960b414)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce1dc34867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xb215c2a853)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de3ac738cf)) (.fork (leaf 0x102a03) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd95ab248)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021c43786d) (leaf 0x125643484))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xba56d236)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x5)) (.fork (leaf 0x16625449883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf15db256)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b43582d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de39c678c7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19623c45883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe45c124e)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ea1d439835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xca58d240)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x13a2540e815)) (.fork (leaf 0x13e2744d88b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xffdf825e)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee35c63857)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822844e891) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x12622c41803) (leaf 0x145683286))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdf5b736c)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61ec39863) (leaf 0x12d653278))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc357f23c)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e27c4c897) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12e82c)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x116a2b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb255d2b8)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19e27c4788b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe9dcc252)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd1d9c336)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2844e81d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x105603262)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be35c69857)) (.fork (leaf 0xde19c23827) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf61cc35863)) (.fork (leaf 0x1822844f89d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de39c678af)) (.fork (leaf 0x1021fc3785f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdc5b1360)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xf61d439863) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbf57723a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x6a054)) (.fork (leaf 0x1aa2744a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf55e3258)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xe21bc3582f) (leaf 0x1378be))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1d239c728e3)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe6dc638a)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1d239c64869)) (.fork (leaf 0xf21dc2b837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xce595242)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1422744d895) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x102dfe260)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61bc3582b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19224444809) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12789e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee39c53867)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc6d8623e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x19222424809)) (.fork (leaf 0x1722644b889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfcdf225c)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb6565234)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16224447889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xeddd4254)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x141852))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd5da4246)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1722d41c835)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x108e0a264)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235c63857)) (.fork (leaf 0x1ce1bc33863) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021fc3d877) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb615429843) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13b846))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xbd5732e4)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x4f01e)) (.fork (leaf 0x1a62cc49883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x12c8a8)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1b42682d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac678cb)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15a2744688b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe5dc4250)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d239c728a9)) (.fork (leaf 0x103175) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x121812)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xee15c1b817)) (.fork (leaf 0x1762744d88b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1308b0)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61b435863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x14227c4e89b)) (.fork (leaf 0x1c22844e821) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x18624c41803) (leaf 0x146685286))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe05b9370)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e61cc29833) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xc4d82302)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x160eba296))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfb5ef3dc)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb4561234)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15e27c4780f) (leaf 0x1478de))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12a824)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e43b859) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe214427849) (leaf 0x123896)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x150870))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x106e06262)) (leaf 0x1e635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee35c69857)) (.fork (leaf 0x1ce19c23827) (leaf 0x1348b8))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844f891) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023c4768e9)) (.fork (leaf 0x2022043e841) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdd5b3364)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf61dc39863) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc157b2f4)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf7de825a)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1bc35867) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3cc738e3)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15e27c4888f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe7dc838e)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1de3ac6586b)) (.fork (leaf 0xee1cc33837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x122894)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x7a0d416825)) (.fork (leaf 0x1ba2744d81d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x103e00260)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x114e22442))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x11e23445883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21d439855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc8589310)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722844c889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xfedf625e)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e63ac738e3)) (.fork (leaf 0x10116f) (leaf 0x13a844))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb8569236)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16228448889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12b826)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3945686d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc214426811) (leaf 0x124898)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4d897) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x109e0c416)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ce1bc34867) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1a233c2884f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x10117b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd8daa248)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d639c71863)) (.fork (leaf 0x10c16f) (leaf 0x125643274))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb9d6c236)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023f470881)) (.fork (leaf 0x340580a012223846010) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf0dda256)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1b43584d) (leaf 0x13683c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1be35c678c7)) (.fork (leaf 0x1ca2b452825) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13623c45883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe3dc037e)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xea1cc2a835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xc9d8c240)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x7a0d40e815)) (.fork (leaf 0x13e2744d893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xff5f73ec)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21a433849) (leaf 0x110619430))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1422744c821) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x20220430841) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdf5b724c)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1e61dc39853) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc2d7e23c)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae2644b893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf95eb25a)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1de1bc35867) (leaf 0x1388c0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb1d5c2b6)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15e27c4788b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe95cb252)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1dc33837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd1d9c244)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xde19c17827)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1318b2)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x20238440861)) (.fork (leaf 0x14227c4e891) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021fc3b86f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xdc5b124a)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11d88a)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x6704e)) (.fork (leaf 0x1aa2644a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf4de2258)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ba3544e85d)) (.fork (leaf 0xe21bc3584f) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15a2744888d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xe6dc6250)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf21dc39837) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xcdd94242)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17627c4d88b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1025fd3f8)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ec3786b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da394568a5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e634c59873)) (.fork (leaf 0x15224444809) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12781e)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc658523e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x15222414809)) (.fork (leaf 0x1422644b889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfc5f13e0)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb5d64234)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x14224447889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xed5d3254)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021e42c839) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd55a3246)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xee1cc1b833)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1328b4)) (leaf 0x1b235469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be3646b857)) (.fork (leaf 0xde19c31827) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbe16c2b853)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12589a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021c428831) (leaf 0x126e46274))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbcd722e2)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x87)) (.fork (leaf 0x1a626c49883) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x12c828)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b23544c859)) (.fork (leaf 0xe21b42682d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac668cb)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13a2444688b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1288a0)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xcbd9031e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762744d893) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x130830)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61b435863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822844e821) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14624c41803) (leaf 0x145e84506))) (.fork (.fork (leaf 0xea15429845) (leaf 0xe05b924c)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1e61cc31833) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xc4581300)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x14620c11803)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14b866))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xfb5ef25c)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d639c728e3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11a804)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14785e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xeb5cf252)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x106a0b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc214427849) (leaf 0x123816)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2744a81d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x10218428821) (leaf 0x106605262)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee35c69897)) (.fork (leaf 0x1ce1dc33847) (leaf 0x134838))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023f44087d)) (.fork (leaf 0x1822844f891) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x114a27)) (.fork (leaf 0x2022043f841) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61d439853) (leaf 0x13c848))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc0d7a2f2)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2744c895) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf75e725a)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xe21bc2782f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de3ac738e3)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19e2444788b) (leaf 0x14685c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe7dc8250)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3ac6586b)) (.fork (leaf 0xee1cc33857) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x122814)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x14227c1081f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1035ff3fc)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23646b859)) (.fork (leaf 0x1d61ec3582b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1922a444809) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc7d8830e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xda1341680d)) (.fork (leaf 0x1b22644a889) (leaf 0x14c868))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xfe5f525e)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e6394718a3)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb7d68236)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1a224446889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xeedd63aa)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x124818)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xba15426845)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x109e0c264)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ce1a433847) (leaf 0x1338b6))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xba16c2a853)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de3ac738af)) (.fork (leaf 0x104a07) (leaf 0x142854))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd9dac248)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021c437851) (leaf 0x125e44274))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xbbd702de)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x85)) (.fork (leaf 0x16625c49883) (leaf 0x149862))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xf1ddc256)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23646a899)) (.fork (leaf 0xda1ac2682d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee39c6b8c7)) (leaf 0x1131a5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19626c45883) (leaf 0x1458da))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe45c1380)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf21d42a835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xcad8e240)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xea1541a815)) (.fork (leaf 0x17627c4e89b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xffdf83ee)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(bitC h 17 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ae31c4b857)) (.fork (leaf 0x102169) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de33c5788f)) (.fork (leaf 0x1c22844e891) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14622c41803) (leaf 0x145683504))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdfdb824c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61ec39833) (leaf 0x12de54278))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc357f2fc)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x11620c05803)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12e8ac)) (leaf 0x1a233c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023846f8d1)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb2d5e2ba)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13e23c4580f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xea5cd252)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xee19c2b837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd259d338)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2744a88d) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x105e04262)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ce1bc33847) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c440871)) (.fork (leaf 0x1c22844f89d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de39c6786f)) (.fork (leaf 0x1021fc3783f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdcdb224a)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbfd782ee)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x72064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14a864))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf5de4258)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c237c6b89f)) (.fork (leaf 0xe21bc3384f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10413f) (leaf 0x1da3ac728e3)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15a2744680d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe75c7250)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1dc39857) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xced96242)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x102dfe3fa)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 15 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c23646b859)) (.fork (leaf 0x1d61ec35863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15226444809) (leaf 0x148689288))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe25bd24e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce31c53867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc758723e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b22644b889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfcdf23e2)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d6394718a3)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb6d66234)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x2023f4768dd)) (.fork (leaf 0x14224446889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xee5d5254)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd5da4346)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x151872))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10960b264)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee3646b857)) (.fork (leaf 0xee19c31847) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf61cc2d853)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3a4728c5)) (.fork (leaf 0xf61dc3a873) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xbdd742e6)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x5602c)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x159eac556))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xf3de0258)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1da1b42682d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1b235c6a8d3)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2744688b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xe65c5250)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1d239c72869)) (.fork (leaf 0xf21dc39867) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x121892)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762744d81b) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x101dfc260)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 19 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0x13583a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x16629451883) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e638c69873)) (.fork (leaf 0x18628c41803) (leaf 0x146685508))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe0dba24c)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d239c53867)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11f80e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x12222408809)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xfbdf025c)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x139842))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb4d62234)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12a8a4)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021e43a859) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd45a1246)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2744681d) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x107607262)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae34c4b857)) (.fork (leaf 0xe21a433849) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822844e899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023c4768b1)) (.fork (leaf 0x2022043c841) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12681c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11e80c)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf85e925a)) (leaf 0x394368670cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xde1ac3384f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xb0d5a2b2)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23dc738b7)) (.fork (leaf 0x19e27c4888f) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x129822)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d638c6586b)) (.fork (leaf 0xee1cc2b837) (leaf 0x140850))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd0d9a244)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x15a29416825)) (.fork (leaf 0x17a2844e895) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x103e003fe)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 20 5 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe21b43584d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13623445883) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe35bf37c)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21d439835) (leaf 0x133e604be))) (.fork (.fork (leaf 0xde14427847) (leaf 0x120810)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b22844c889) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xfedf63ea)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d639c718c3)) (.fork (leaf 0x10616f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb8d6a236)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a228448889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12b8a6)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e23bc758e7)) (.fork (leaf 0xf61cc3585b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd7da8248)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4781f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x10a60d264)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ad47ea8fbf154d402e7ea8aa2a013261c3225007930a09da802c9890299400e4c48052a0031d9c4cb4fff92ca3ff63bb88b89ff7263404d83cf01f53fe63f683c507253fde1d283949feb1a5c51386949fe70c747c84ff188d63fbe32686949fdb0a3c16a4feb8c3618744d24fe98ec2232c3c74fe781fe26327f2cc8d191e3f8e3bc829113253f866378f9f18e1399e4c680fb1cce04027efc88911163e4a7eec2b31ce20aea78ec98f0cf2287c33b4fbb86120dac13e83629f6b2b6c56e8fb78b4202244ca4fc596be3e745b04fc196fa19645bf4fbd96da277c5b74fb997163e945c64fc78b9e26427eccb4b1692276458f4fd39666039459a4fdb9fb62d145998b351f9a3f6c7e88fc3168a3f4c57a8b05162e3f6c7e18fcf168a3f4c5a38b2b165a2c7c5898b031fb22bca7e6cb0913ae2c2a7e9cb3516662bac4e58aec9fb73f6c7e98fc3160e3f4457c8fcd15d23f2456c8fc71f723ef47e08fc51f6e3ed47218e4114d13ed67da8a769f6f3edc5424fc59f8a2a3a7e0cfc115393ef67de8aac9f733ee455e4fc79f8e2b2a7e9cfc31fa23f3c7e48fcb16362c745848b0b160a2bd457b8aeb15da2b945698ac51fa63efc7dd8aa5154e2a8454a8f1d15253f4e55a8aaf156203ac7e94fdb9f863f447e78b2f16622c7c7eb8b17160a2bdc7eccae315b6271456e4fd7963e2c244e98b0a9fab3f545488f9915253f567dd8a949fa718044c64fc395f63e8c57e4fd19f9e3f345734fcf9f9e3f447e18fbf1f762adc55c8ab1154a2a9c5508a951e362a4a7e8cfcb158d3f3e7e48ad49f9b3f347e58fc715913f367e48ad69f972afc7d08ac09f932b347cd8ace9f8f3ee47e18aba9f733ef47dc8aaa9f7b3f047de8a9a9f833f147e08a8c9f8b3f147e38e411c7e299a7e3cfb514e93f167db8a829f873ee47df8aa89f733ef47dc8a989f7b3f047de8a8a9f833f047e18e3f1c7a29927e1cfb514e53f067db8a809f7f3ee47dd8a969f733ef47dc8a889f7b3ef47df8e3d1c76298a7dfcfb514e13ef67db8a7e9f773ee45438fbb1f7a38e471b8a5e9f7b3ed45364fbb9f6e29ea7dccfb91f7638ec71c8a609f773ed45374fb994fa3ede4c48a789f6b26145354fb3801228740054fb18012286c0054faf801228640054fad8012285c0054fab8012284c0054fa9801227e40054fa7800a26d40034fa5800a26cc0034fa3800a26c40034fa1800a26bc0034f9f800226b40014f9d800226ac0014f9b800226a40014f998002269c0014f979316261c4d04f95931226144cf4f93930e262c4ce4f91930a26244cd4f8f8016260c0044f8d801626040044f8b92fa002a7c4c97900153e1e4bb800a9f0b247c0054f83923a002a7c0c86700153dfe3c680069efb1e2c0034f7b8f12001a7bcc787000d3dde3c280069eeb1e0c0034f738f02001a7b8c77f000d3dbe3be80069edb1dec0034f6b8eaa000a7b4c75300053d9e3a880029ecb1d3c0014f638e9a000a7b0c74b00053d7e3a3800a9ebb19840034f5b8cbe001a7acc65d000d3d5e32d80069eab18c40014f538c5e000a7a8c5bf000d3d3e2de80069e9b16ec0034f4b8b72001a7a4c5b7000d3d1e2da80069e8b16cc0034f438b62001a7a0c58d00053cfe2c580029e7b16240014f3b8b0e000a79cc58500053cde2c080069e6b15fc0034f338afa001a798c57b000d3cbe2bc80069e5b15dc0034f2b8aea001a794c573000d3c9e2b880069e4b151c0014f238a8a000a790c54300053c7e2a080029e3b14fc0014f1b8a7a000a78cc0070a76001278bc0070a72001278ac0070a6e0012789c0070a6a0012788c0070a660012787c0070a620012786c0030a5e0002785c0030a5a0002784c0030a560002783c0030a520002782c0030a4e0002781c0030a4a0002780c0090a46002a77fc0090a42002a77ec0090a3e002a77dc0090a3a002a77cc0090a36002a77bc51700113bd628a80089de7144c0044ef18a220022777c50f00113bb628680089dd714240044ee989e60022773c4f100113b9627780089dc713b40044ee18916002276fc48900113b7624380089db712140044ed987d6002276bc3e900113b561f380089da70f940044ed187c60022767c3e100113b361ef80089d970f740044ec987b60022763c29f00093b1614e80049d870a6c0024ec18532001275fc29700093af614a80049d770a4c0024eb984d2000275bc26700013ad613280009d67098c0004eb184be0022757c25d00113ab612d80089d5705740024ea982b60012753c15900093a960ab80049d4705540024ea182a6001274fc13100013a7609780009d3704b40004e998256000274bc12900013a5605880049d2702bc0024e91815a0012747c0ab00093a3605480049d17029c0024e89814a0012743c0a300093a1605080049d07027c0024e8180ea000273fc073000139f603880009cf701bc0004e7980da000273bc069000939d603380049ce701940024e7180c60012737c061000939b602f80049cd701740024e6980b60012733c0590009399602b80049cc700a40004e61804e000272fc025000139760028023000d396e0028021000d3966002801f000d395e002801d000d3956002801b000d394e0028019000d394600080170005393e00080150005393600080130005392e000801100053926000800f0005391e000800d0005) (ReplayFast.packedGroup 6 0x3f2e5ac8fc9167a2ccc59a8b571696276c5a44fc9a3c22ca45938fd723c7404c58751e1a026405458a5013a02647848f18fc91f96477c7ea51e39f6a2b828f0d1cf15e1477e8ef898d156215b455751df955e448c55851dd98c23ea463151db99363e9c64e51d9a3b226346b683d51ad547666b590c11ad9475e8eb89971bb223f46ed51d7931e37642278ddaa3ab265c702916d1c05403e7128fb11c4d474e7168fb31c5d405e80a8b19202e473c7e88af4a02b40548e98fb5201d474e8e78af2a3a3306c11c8c1ca39f2bac04e8aeca39b2d245a586290c463e5a8e5ccd919da33bc66f8ce119a6280c66451c98f5e1ea446151c7810201da8e2c995061209c41a251c38a9a17ca8e0cf971f463e528dfc28704d546f63b18804a377154c33d51b58faa46d28dcc8e9149a238a8dbc5990db544061d783a5220217da8dac7db1f2d46ce47b88e6a3631fac2ca858ea35f265c4c98763114a3dcc7be87bea35b196404e86ed041546ae4c6916b2353170c2e28f92a34f1e4c8d2c8f511cd3d864ca859b0b8a1ffc7b08f92a347264c487907123461dcc8d051a3a2961ef28d0d0711f25467e34891931e6e3e5a8cec995232e2944401519b932e228452088a2a33326347a48f510c09465e3fd8994a32b07244d151938d1e3d5c3485191860a0bec7ca518f8e861944347518d889e3f728c5c039060a0ad28c2c4e7230a462689d918781263e528c2c1432279460e6988d3321c221244ca5181838e05f28bfc999126a294449e4ff386323fca8bed16d132d45ee25a8998a2f31cec3015177932640f47ca8045210145d64cc896510fa24d28b9c35b1d7e0d828b8c87510ee3e4a8b7c675131d45b64a684c5133145ae4c686071e8a45a63098f96a2cf072c0e68f90a2cb2524436893ea2c71c8c121898ea2c33af47ca515f887e110c4d1515d9346092410c8210a2b7271c0ff5159931e05948abc98f027606c40c25155843604ec1005153898e087c0fe51518292082a8a7c1cd00ed453610d81cb026e08028a5c79b0f3a3e4a8a4c3fb07f23e428a3c949228145164ca88011482200a7a2c98d0c0e3d143015143a07a0ad28a0c7fd132944fe44e8996a27b086c109513b841608447529139843a3e5289bc6250c4e269289ac8cd1192231c4658f970c3e18844d251339b76233c6de5131a0b60d74897c845225b212c7cb512b9f42071476e806aa2532114421884b1f2e1aac4d2512791ea1e5c471512583f6270c0ff512380a215bc4c95121850a0dec1ae50a389be428a88fc62b0c5a269288ecea31f29446e4c886cb0e1144664c8909b0e1d445e85f88c2a22b382c2748e0ca227194c7c9510993221c7c88451118df61be44d250f788be43da887c69514461a4a886c71f0e11442e41e88391f2d44264c885c70e761c2a883c8d111a62692882d0911269440e440887f1f2544062cd8994a1ff0b5c4c950fd97a22f9a87dcc1b0442307287cc6150c2e42fa87bc28f05bd43d6512860ca1e7040c4c650f18e222642877c805132943b679c8f531f2543ae3bb8915211143a645e8a451181439e31c8632a1cb194c45c4ff188d23fc2871cded1f5a37ba870cd3106e234ca86fcdbb1b7a235446b8f96a1bb04144c650db861612ca86cc98d139203fa86bc397140e0e4a86acd031a31434e6bc8fab1af5434648788eca18b383c86250cf90d6265a866c31b0725432e1f784aea193282425b50c7932611a416b50a1a1423862862d0a11c2d430e46488c71349430643183d1132542fe4b08959134942f639d8990a17712e44f884aea1731824511860aa16f25843a0897ea16b22ec52e88bea167218c2b59098a163170c2c750af8c7a3e5a856c4c32157073c25a50a98d7218ca853c4c30969429634e86a11349428e0e784baa143384c7d78e14a13f283c1cd5099a132263284ec98d0ad6425a84dc6cd0d963e4a848c7f1212142663018a2d0c09425e4c6873b0b8e180a84aca0b0729424e4c8871f0e76171c3854f3f9e7e3e4a848c7ef1f25423e3e687cf13494236339898ea117256c4b189a4a113264c3df8a490f79421e183839aa10b1c3c4c8505da0ba2652841c73b0e1542064c9907f13fe0b5a83fc2db132541f63638998a0f73ebc27a50798c86265a83bc4b3133141d623084630d1d41ce0a08214a0e3194c347506f9f3a18dc319506d86de0dac7ca506b86da13541af50698f8229143e25067910a221c7c950658fa21f2c7cb506392ca2662830c4dd095d416e417905aa0bf0c941938f90a0bb3ddc400905b90663e5a82cc653110e18ca82bc697146a1a4282ac10902163e52829c9f50db5414626f84aea09f1d8c826c8cb113d412e3f187e71f254126257904786460c847c85045842a279410850438f86264a7bbc9950ffa3ddc400504186220c347c8503f862e0c547c8503d85c20b9c7ca503b9c6a39127f0cfe118f540e67f08c78a06f3f8463b50359fc231d2819cfe118e53ee67dc8b96a0633ee45ca502f9f722e4a816cfb9172140ae7dc8b8e9f833f045c450299f822e1a813cfc1170940967e08b82a0473f045c04fc59f8a2daa810cfc516d1407e7e28b66a03b3f145b2501b9f8a2d8a80ccfdb16b5405e7e18b04a02b3f0c58150139f862c02808cfc315fd403e7e78ae29f933f24569500d9f922b427e5cfcb15893efe7e58ac29fab)) (q (ReplayFast.packedGroup 6 0x2d3c8e752fda3ae4bf4815902316e22d3480d52fd97322e6a8ebcb37201f2c345905011954240428e9ca9f202140ee81d91d3201e38aa8e9d1d31c6540ee81d91d7201e38a28ebd1d31c61438e8718deb23ae3782871d0e31be9477e8ef8de923ae377a8efd0e31be5402e8058de723ae3772805d0e31be13efe7df91d91aed3efe8698d84a01b40348ec8d74a01b434c6c14fb59f6a47646b84fb5a1a635fa80ed01d1f6a3f9464c4fb5a3b6329a80ecca919654096812901d1fca325a80ed1db194940966548cb0a04f409c8128fe5192940968ed8ca2a04f32a4657502fa05e409c7f28c92a04f476c650502f995232b27f0cfe1205e480462f502fa3ba31b281cd039205e480462e502fa3ba31aa81bd037205e480462d502fa3ba31a281ad035205e480462c502fa3ba319a816d02d205e407c5ba9026a05b2e645cf51cfa39e40b4812901d16e5473e5cc8b9ca02340448e78fb5201a3efc80591dea5f721ec31d86c124ed430686083d5131945867cf82bb1fba458413552f99cda042c73a8119056a0ebc2fb52f782e605d47559142a253212489450499332136c82452f59332137c824514f9f3602548a752f39f3a05ac0a28132a3f734c4699918323f54bc64ca859b10822002977cf9b0b26163a8dec995107e46f2976c31f078a0e4a7d8cfb112f54bae7cd807d00ed47b61d291eca5d346e44748473132546fe7cf91bea5cf0eb488051bb931e1a7c8dd52e59f3602d404a8076a5c7263c47b86430cf146c67cd91b0a2b7086c09d915b22a946064c7803923014b867ce90e6a5bf3e6c04c8076a26b3e6c8a75165a2ca266289ec141227944de46388c9226e44d296ecfb312fd43ae8758992a5b7430486650b19f3642c2859d0b313194b6638f8990a16f3ecc85b52d78826106410552d59fae09527f4cfa71fd141667ce9058a5a70d845008362a5a317d451485faa59f263c0c089dd03054b362ce8fa30e02211c2e052cb933212dc50784b2a1b3436487952c98e162642963cfa301654b1625b8998a58712bc4cc52c1897226627d4cfa90e914afe33d898ea57b0cf44ca52bb9f3e1d5a7d6cfad12414ae644f89969f5f3ebc4ba52b79f4e1e3a95ac7bd13254ace7d8850aa5631c344c852af8e122642956cfa30b814aae4018994a5531ffc4ca50058cb24012953cf9f04d54a964008994a5473e842c152a19f5621a2834d06913254a7e3e38992a53b1efc4c9529b8f82264a94ccf9d02654a5e19f8994a52b0d044ca5293868a2652948cfab07d94a3e1a18994a51b3e6c03b528b9f3200aa944cfa705414a1e7d2815ea50b3eb42465283830e263a940c181131d49fe7d0806aa4fb05f44c7527b8306263a93cc185131d49de7ce8632a4eb3ea413052739142265a938c8a3132d49be33c898ea4db19cc4c7526b914a265a934cfb112f5499e16e8992a4cb0b544c9526392722662930c93d1331497e7d9897ea4bb24d44cc525b8e1e264292cc89b132d495e49f8998a4ab24ec4cc5253926e2662928c0fd1319493e07d898ca49b12c44cc524b8c122632924cf9b0b1d491e306898ca48b180c4c652438c162632920c605131948fe3888990a47b181c4c64fcd8e1626427e4c7071321478e7d98518a43b107c21189a2a03f407c90e8b531fb22d245a58b550c322cd459c8b2323c62c247e38b0aa43b48747e48b3516663f347e48b33243a48f48f18b25161a40448e78fb5201a3efc8ef900b153e26e45504fcd963e2c8c7e691e2a47b2c2405d8b0aa21734c48858d32a4771c244c8511b93221c7c88d523982fe263a91bc99912ce1b1c8bf5235818603047c852338e3a167c2fb5231931a093402480faa45f2f2c3518bcca45b0c1c8368346a45704044c64fef8d363fba914d05723261a7c7cb52279082211c4d2522593260b5416b82811cea3e52911c907244323a452588e0a3bf477c5594fc99f922cf28ead1d51c11487e8ea8e06a43b3f2459f4fb59f6a2b7a8e7d1cf15dd486e0b381691fe5486647f88e8a42f00e473b82b4a42b026c126820aa42711b422b89a2a423378c4848de4a41f337c1748ce0a38f3e6c18891c6a41b306c37b8c1ca41734c441a8d32a4130acc76082b4a40f41041d4839aa40b1abc0e38f9724073e9c7ca520198aa3f5c62951ff984e30a460d8c1d181e27dc60351fd99be1f4c67051fb908626928fcc39313a20e728fbc73b0e0d47d67cf8309237d47ce2358917132547c682f84baa3df23dc8dc51ed860e0e628bbc993079245da8f5c90f23d3452c47051e7906220b44d25061a0c226628f2c09b09ce082a7eac219042540661d083bb07393f4e234816508793f5e39f8990a17742ec4cc4fc38cae1a3a7e8c90720e13f3e4c79079047e05fa7edc383106a265280ac2d91325405e7cc8548a0f304f483c898e9f8b0d6468e4fc186da0da44d14fb999be0bd46704fbd9f5e27341a584f4a3c347847de8fb91f8240845bd8fc5202e40547ed8fcf1fa23f0c5ad8b4916ba2c247eb8fd316162d2c2ea8adc9fa72b8c57b8fd316162c245a58b4915d62bb407085fd13193f4e5828af316062c645958fd31681405680a8b1320323f645935017a0323f6480b8b2b16863f6c5ae4fbd97322e8a8f0cbb7176a47845d28fbd174d47868108b77205240c47e5cb99174140868108fcb1f922d0c8f090171659) (q (ReplayFast.packedGroup 6 0x40868108fd9239d5106674943f997a334aa1ecdbb11b236f2a1dcbcb03722f32a1ccd31070234caa01d40322dd4fe69fc8992a86f139c147835b14220d9aa1ac64d11823d7434a54339b3e36baa18c98d285f026c927542d8ede3e5aa15d031203d506e7e18657283550a65e586af1799509e5f98bfaa25f34c48978d329e933d247a192a4a5bb242c96e4f4da1de3d348a05425932e21cc3b288f51eb5508e3ad92baa843264c94d8a432085507e5e586a91799507632b89071f86506e7958694a7ff4d249b9934b1aa64d3480693fea83302741ad5417932643041e2929b0ad626328ccd1992549505609181271f29504e93b8f92a82334a469f540f80f24a32a06cd3f1aa5502e1e4898ca81331f48008c7ea72301349c8540785164a9aa02c3a90729500e47888f9134950064838fc2a7ff4d446c993f727fb368c9fdcdb31b854fe63bb8905253d3f6e7ed8f94a7ef4d6498e90a1264240c4862901ea7eb1bd47cb53f397f6303a9f8c597249143ae2b590eaa7df263442e898d0b5e15ac9224f5ba27e3d6c93553eda48e28ac91e53eb931a18442d3924aa7d326543b2895722814f9e229843ca7cb48549f1865911714f8e273814b24293cc679a8f310be94f863ef87dd13494f7e9df835aa2030eb43089100a7bb137c96153db817a02fc7c85001a00209d44ca53d9888e00ec15953d7841e278410853d5a02e3e4a9e9c90b24bd4f464c7920927024a029e7c99909be42ea9e6c99909be42b29e5c949133245f40e7917aa793153c80b53c7a2c64ac29e2c21b02824e6a9e1c1671f214f0689b93a30aa64b429dfc09d013649129dec7590ed24aea9ddd2b525363dbc8cf53b99f22459c9d953b7841e448410d8f94a76b04e40a39298a26b0c7405e9134a76704e40b09298a763243c47053af843a024c10753ad9fba463447e898ea757166c30885f6a75349c47bc913ea74f21bc4388f92a74b3e448b392f2a747232c4668f96a7433f5c958539f931e06d401c92cea73b271c947539b8426273410a516d898645b4929539991ee23b29cbc247049e268a9cac7310e2e4b229c9c271254d4e4601780bf02c64a2a9c7c28d254d42b68568998a71b266426f92c32717076c0ec8f90a7133f5c7e45387836206d4836538587ee0fd47c85383a4fa279c91c5381836206d47ca5135813201f489a516da2da265a9bfc98f047e04e491c537d933225244399252a6f71744924537990f221ec7c9537790f24dd63b892ba9ed7075409c81f89ecb3d947b588b8a6e734fc6a090e11a4a341c688537193221c6c92d500b9b7e402a9b7cd9b1b614db66cd8dac9f6b36346b08fb4a6d734dc6a55369a61a349a7b0cd0d1a4d3d9e6868d20a603339467d5201a402333a983ccb9199d476e65c8cd4a3bb47748ed5309984230ca819cc21187140be97f8c0aa06b2fdc605530f97ee304280dd01b17cd4bf697e8bc2a62f2eac5e15319a5fa2ef298acbab177947668ec93152632363a8ecd1d91b394c5698a8fb5262e358a98ad313262a3532989d311262634e2988d30d2622348a986d30d261e343a986d30b261a33f2985cfe52616339a7f2d2011fca3342900d201206a40bc8198c84a403480465d5035a60a40d49848c4aa60b4c149838c34a60b4c0c9828c22a6074bfc9818c0ca5ff4bfc9808bf8a5ff406c97f8be8a3573c5c78a9199131a45ac2e191ab1ece3d828aec9f1098212fc8ae501ba046406c5e95023a5fa408c5df52fda0564bf45d653679f32012c01551c1860a1f643f082fb2381481635481bf24094d964c8873b0ba61c1a854c8711f3a194c31d90a8a1cf3e7443d86cb21cd4d8e43287a0a6c3246c323535f84b205c29aec3d9018d4d6e1ec8054a3ab13ac0a7500f8a0e095a8ebc505084d404e2828278a043408480951cfa0422ce48e791d716a140ae810902b201e2cea871d0e323a94c7e98f91d4a647438c9915359a63e4c8a9abcdb91b914d566db8dc8a6a736e46e353519b6e371a9a7cd951b514d366ca8da6a697355c7df53499a5e35129a3cd2d1a894d166978d42a68734b46a153419a06346a99fcd051a314cf666d8cf0a6773374678533999ba33ca99bd01d19893f8661f8fe0a66b31047f05333983230aa998cc1718554cbe60c8c2ca65b2fbc601532b97e230128f0d1e117bd4ca68f08bdca0272ce48155021a042404c5885021961a2c9281dce1d2075407e70d903aa053387471050319c363882993d327178d3f2e9938bc4a3c34c9c8f08bc8a05b40b45d75327a64e3f2c8189029203e40845bc5327a05a2eca992d02d176140ee70f903aa143384485051d59c024752991cdff23a9487e6fe921ea64337ec90f50e39bae438a98fcdd521c5477e6e991dea63b37448ef500b9b9e402a98dcdcd2015476698c8d8a9f7f35a47df500d9ace4032869cd6521a647646b950d3a1a6360298cd3172632357c8ec8d6ea633434c6be53179a924c5669a93139a3e4c46685930f99f24c36671930b999a3f969008cb6a03b322c80e502599124092813cc87204d476e641902ea40340cc90091db19023f9464851dba3b6327a900cca919553f866288fe0a073313c81c5037989a40da8eecc49206940ce984903323ba311c9008c56a3bb4774632530998624c1e60f930598124c0e5fa930197ca4bfe5e7901b9776408e97e8ba8a057) (ReplayFast.packedGroup 6 0x4e9c3ac92baab2b45c43af92baa91342848ef9488ab27338417f8cdeab23337c5018ce0a6d74dac7da558f93221cd492d558d93223f349578fd714760842ac5d1331b5e36646cf52c59332493450692c4ab13263c94189bb24f1561e1d28994ab0b26447e48a2f24b53ff64828ffcab07241c47055818c8223dc89f557f9d8a3e52abec1f91d1a07faabdcc0f184955e698e93fda9be4ff28e5d1cb291d44e610d9138aaef0c3c26184baaaeb193448a8692aae7240448691e6aae3266426e81cf259555be18a827128a555b643693a3118155ae4c9901513fa43fa85cd0b9131955a64b29164aacf0fc49c7556584e20af2ab1c5692ac3153480b555f89ce4542aaec1390311556e15b89fb056955660e081c51345555e04b928caaab02d405b8f90aaa70ec44d15551a412485c7ca554f9a7e370c6a98db3201a5536a6f8da2aa97026ca9c5549931e059ca9255479f6e07eaaa2c9fb2529550e2cd8f96aa83493c4e79250aa7f41e492c553d8d8e25a44a0553b8b2a1d7c7c9553986c227f41af5537a21a2642a9ac04f218d547ea8f8996aa673f8c1479531918628d445e552f81360d82a96c04521b154ae4cb894910da547aa94c71f0272263aa93c71d0b3e17caa92c98f088e545aa91d0ff20fe47cc7f188b8aa431af44a78940aa3f4ae4519926aaa3b1b1c4b38940aa37212c9d195199f420dec7ca5517807648e2a8acfa11f2d544e4ca875f129243baa88c775257553964c894e524b61b1ca87c2131392083aa86c139047e07e2a84cfd70e6a5422a85c9151ffd51be4cb8f9326f251ba9b8d3711321542604d820aaa0f21b44b28940a6e31cd49b8550581364942a81c2711f2154060429294a9ff3f9c742924ea9fb13fc7fb4f3f9e4a3da479f54fb9992264c6748ceb23fa32d498354f992ce4972a7bc98d0212024491554f597962f340df81c71f2953ce1e791c581360d6a9cec30904e24e748e251698c2245a2a78d2391d4e4a02754c1f91d5207f2a77c273057553b62b5923ca9d7043408789a2a9d30c241469392a9cf263c32088f724d953967eb87350425538e26192bca8973e947cb51d39f8e48faa3fc99528c64aa2908d21128fe474c6778d0119d2512a9ffd21128fe474c9ff53f7a4224fda98fd211263d4766a3f91d320225204a0491d91b594d2ea3f934a9f6b474ca3f8fb4a0174844805531ba4224c6a869d47f21a54c968089324a3bb50248ee5027a812409a812d40920494cdea0493369f9740447e5502da02240b297ed48120224bf2993d011264d4c36a40940920224c346904fe5a0225024a408fe4a40352048089409240140be8089481205d4c0e808948126054c46a40940920224c42985d481202250249858cfaa63352048089318a60b4044a409304a0374044a40901aa0474044a409022a0574044a40902aa0434044a409020a5ff4044a4092ff18214cb6994932ca6574ca49955369a0225024a409368a6b348449ac50e3a422438a991d2112645477e90891dea63b484498e534fa3a64d3a9a6d1d326994036a3f900c9f7f51fc6ac8fbea9c3474c6c854dfa3a6364aa6ec5cb0b9a3e4aa6dc4e308ba0f2c12884fd23c553660a49298a9af3e447f9828d06b5531638e94c4a9ab26449b2873b1f2617447e44e6fa47239bc93c51f7a3ee2642a69c5c5202d53462e293c8a99f43ec61354cd91de23cc4d254bb931a3c4c2ae916aa377263c8dd85530d3e52eaa65c3c1072553267cb93a30eda22faa63c6c30d8a1cd432b8f651f263c8c7e154c58e761c4aa61c85124d1508e3b99422a9834aa451f92a4a97f1fa43f58f92a893259c4a49448a97b263405c922aa57f263c95f94bb946645baa5cccdf23823382a5bc9930ad6245495a54b59fae1d0c10854b39fae1cd40e79044a9630dd41be89a2a95f0b9c01b82b8a95b241c47454ab93321b1c4b4925ca157266426f90aaa9532d2c30c8b48a94f2c242e48b0aa39f265468490e1239d5296273814b0419528e4c886c713221cdc38354a190da4e8c938549fa266370aa4ec7631f2d526ea409011204648bc87e5499856a525e17182e51345525681e828324cd524e041821d040152464c88fcd24b6174c84d548f9326483c67650878752421aa46d20f19d1522e8509489a6424314a3e54878f221e547c951e1875a425684a8396a8f70f04183835aa90b23d44755329a0224ca4a428bb9290651ec8f054859f964782a41d43b1749474e6c388831b1140465b6907916dd5206a4090110aae474aa40c98f23a600fc808547f9aba51446ad547d9c4640eaa3dd02d264d51e622f843ca8ef48bc5d34ec99096465a767cecf1d920d82a3ac09d0b5e0d7aa39c96710fa2502a38c76b257546668cc88c0a8df1d7489f546d851e0f041b2506f9f26440c32a906ea8d7012ca34c02f2515519e9258f292489519630a86171349518e51490eea8c33dec7ba92a8a8bf26347cb855f22d551764c9890f0ad64eeaa2dc98d0c22169492554598b5242c2a2bc777118951564c9890f0ad64ad2a29c289254d51461da88531329513e019928aa13326342d79098a3333dcc45c4f439e864662a26c3c123f1512e67f93ff9a2e34a49ff544990da498aa23c2ef1f29511626e84baa81f0234a0752dd92c64b72920c69b1f2d3d0e7a58f432481510e6d78dc0a39f34447eccd251a75)))) (q (q (ReplayFast.packedGroup 6 0x5b46061804925153a0673e8e8106b55b3e1b28e8906b55b367f9938f1f214ff61d28307073d498e4cc894f0fca498a99fccbd19b2472c99c8d01267e34549a18d292b8634fc9a895ed27fa4fda8e5ccd923955b2e2b5868ead9321dcaeb56c79a2234ac9a495c326a24d64850947d218a4c8498e8dc31b665534af68d3f26e65b169058d1ca84f309c8ff920d284d5b0e7eb92c8ad83158cb4055cb8ac2572ab5fc44923355af62b5873b23255aee66f87e119c15ae687d8c24ad6f17642eb92bea7df4fbc3a1898cad6b130495956b39172295445d4fb999be33847dc9446aa0f2524a8351f38d2e1a5489191f324c95ac632c809d1f6e4924b3f56af8ac21a7c3485543aa862652b56c08301bd5aae2248447293a263a82ec5ab2489550eaa1905cad53158cb11562f932a20bcb17542daada4e8c326942d11855a9e9d1876f11855a967828f090c721944b3f56a3843a543cad986590e061a3ab50c6592a1d5a7e10f82191345437604790dcad3b1964b3f569b8cb2083a977c5a325dd5a6610d81432a1d40564c99267137e4052a21d31b1b3e510ab4bc99308e2013c9325553876e554ab4ac65524ed51ce35b9472ad27033c06682b8ad23241c21488e8ad1f0c7c92e568d889e265c47b898ead174e6c10d9188ad13588450f93aaad0f026c1e2835aa64f3114b038c42a69f4d3c993968517814c9e9938bd8ad0b2f2c5e689ed17715a0e67b831f19e95a062e693c8acff4de4a095405861e501292cd25914aa44fab3ec735132159ee7998f96acf300fc78f82b7089e111c4715677a2fa252494a56758b8e2632b39c1cb07e65362b38c087047e07e44f781f6acdf39a47329282acdb47cc22f88c0acd721cc4cb560d933221b4b06566984fe4a9ab33c98f0d961b349ea803f259d599648388f511d951ae0b4946aacc717442e98f92acc3264c02783c924c9597e0db81b313455976439909b1281596e2ca9248acb343041ce56579f2a44e404296559d1656a4add92c6aca726341e28e66aca32f54917964cac9f0c1c1e09624ac9b2e9c98b898f17aa2f5ca1d8bb92629592e45a8daaa54b0ebc952564992da497ab23c44127cd59164c7813b037e49e2b21c56b2c45590639b85c70e2558fe39b85c70e2558f6ada963b9a7634f49058d1d1ecd58e648788eca4df263c34d863d24dd448e2b69123131958de32b8907117158d601f9016ac67021c0fc5631a26e4b42b17c76328fd58b68a59562ac57159c2b29264ac530eac4d15627a2d2491ab12c3a507395656a5f9594ac471d0c7e156218b3618442fc549d932e25249d194a12a5618f4a4e561f9b82477a84cc98d10ba4262b0ec1ff138e0802b0dcc1b04663072b0cc995251e271c949561799d2483ca7d561592925832b09c7371f914cbe4a98faea6674ccc9978c1b183a304c4fb8c069e9717d47a585f2ac2345f44a49570ac1f392c7288ff3050e0f041ad560d9332494c51e9256a04f3f1c95754a7931a2ccca539020a933457ca4c54df89be4f7a9a5d34b29bd3efe7df94dea69b3efc9a65037a06e409a7e5cfcb17b14d3e9938bdaa9bf537c9a7501da9be3692869d0d31a6e3542812d02528124074663560ba04a330aa70d0251981434e86994e0a01b35548065609a1c2265489786ad0d5647eab03c2430e56263aa91d0812a4558168748993118222f448c8fe305a9576e78895daabcb45c4af255e39c9e578aacbc76b2b2d56567859594a94352844cb54c58b8e5312ae8cf0b2ba152ee78894baa8d702dca3554238f22508ab01c3c107355126a248998a82f0f04a0b56018b8e1cc430a923ca7bb1af44cc86bf27b94dde3f79376a6f71aec2cb937aa76b05849da5395a72a2642affc999129221b449b504fa09e265aa30d17d099553463cc94d0a0df3c34837556f87ea55baa74c3f129d1518e3ec91910fc2512aa60d4c113294b7642d92dc9ef73dd44ca8f7b28c65182803d001200d4c5e9929316abfb259492b55fb9dba268aafcc3f107e63e42afbc6bd24a557d69538f90abe726648a4924cabe325244cc55ef87e2514aaf6cd53201957ae8a58992abd315ac34755dbabb6265aaf3c44d256557967c986510d66575aaf1d38528a55786439894924ad577e2aa8557056557763f28998abb74e8c31f92b8abb3263c2a694e6abaf18ec93b55d590fa2662a68c56329a1574e2b194d32792154415954d38ac6534aae8cf070fc61dd4aca55cfa92e0aeaae6c87d120a3ffa858c5952161572e34f8692ab0356044cb55c98a96405aae3c3c9073d41be7848f050d6641baae2c98d245626f487955c3a6964d32ae0ccb5197956feac99599134556f6811901b21fa50ec5dc559b9b2e344c6958d3f1aa6566a86ec98d245626fc86e55bb9d063a1c0fe55b990d624149cc55b79a7656d6a708d4f21a556ce4c88e5b1ca63f349578fd71476023c89d559ba01a537c6d1949f29c2434cacd8d4eab63568c7e455afa9f6564467455ad9cb6394c89c808f27ad56ae0898619131956a67478e9503f93a2e7458e9103f9569e38f958cab4b17dc50f85f8a4831a7c92055a38d8a1b0c7c955a196962d2408994a91319527e4cb8d971b3e36d49ab9359214251f48629321293e4c72acfc95524d1458e4c891632b3b3f3451d92aea81b5034806559b9a763d841858d06ab33337c1818ce0ab2f) (q (ReplayFast.packedGroup 6 0x3384a70933b21aa4d0c66b8ced1a0234546948d3f1a8e57b47df9351126637dcba38f6d1c1a47e458f8d972ea655345d3964d1b662fac6e18f531ee64c8c61b9035214240dc984947d197a47748628cd3260e4c84674930123be33fc68997589f0f465c1d78f87109a0e74219975113221c7cab1910725915d46b268beb1ea630dc81b8cbd19a633a467f8d111a4a34ecada901d1b66370c99190a128fa431499091df1b8236bc6cb8d9e9fd326447a0890723323d54bbc8995297e5d144769583063e5d1c7b683ad23f24d8c7f4843b131a3f1c39d85632592405cb03866f2ea25492baccdc11a4a36bcb77cd3b2ddd5d164c8976f120e46647aa9723196a452c66589932ef226547a089331bee1f9468e831f0cae341c7be8ce11ee234cc7b68e0d1e2e3c4c86f8dab2e8a236cbb35745ad06301c0e88be10d7a40ac6a38dcb11d230bcb96502bae62529c9b18b1f20554d8e1d6973cae5b2fcc99690fb26623f8499b933d21aa4d0c992934f17da2ffc6098c27187640e4a708cd719da340468a8d291a7e57b47df935126b24284a3e90c526424c746e18db32a9a40746cc95b511ee34ecb268d2517d634447a9972d19fd441e4c98fa71fae1cbc39e873b2736441c4c691392a660b9c80a4f41aef23dc47b6947eaee7264c3b69756ad830b1415d54918e765242bbcc3072ef20e947f4c39b2e8f0f14ba3898caef33db4bbc89911f8e0c1c0e88f171e263fa4b6084df2ee628e4bba95312746265abb9cf6d2ee6130c7b68f412a623f8c3b7876d2d0e264c4c690090e764d8cba256c19fd226447e3976f03a23db47d389990d7a1b1c36597512d823c5c7899759074a0c1c7d38fe30ede1db44c983c12c4a13e427e977b2c0e08ec7e6873b131a026c1b1906b06d25d72bbdc44722b65d547298f38aeb35d64a9856c1920e466447491eb0cb25a344c9900922725b049cd89c71fae0804b0392c8aef35d4c4c757778e762632bbacfe30ede5a1c841d08313195dce2279766a6c7581c7e6500980720b9caad56c19f4e5d1489c960727363f5c7e64f419e2e3c4cbac4f398072450a7f4c3a513220c1c9118fe9074a264418381d11eda026c1e2839d09fe13e427e89990d7a3ce47a08fe30ede1db41b1906b13260da4bae823b043258727f4c98d2e8e0e7427f8fe913323db4b6087a32ecd3fa67be8f711fd2265a79cd07920995b063b596c121353d067be8f711fd2265aba3c3c12e8e15ac4c9576f93225dbc7b88f6d1e823ce49548f0b1e063c240e88f190d9a2664b90890711c2488c4cb904d2ea6232c83c90092a6219243b693630f3d5dc61e2898caedf1aec4c8576daa9a36cabb5d76105655da6a848fcca6c33c64826975320f21b5c80486cf26c21b42bb3c997119649aabadc3b32eb54f0e0b493c2aecb456cbaa5763a6124772ba2cfa722725d140ff57618aae00fc4c7575f807e17cabaed4971346114c933575b806e0af2bacd3a3132d5d5e2b49042aeab44e47ca808504015d4e4cb88cb2a3d5d4683c904c9eff04fc7ca574b86c627341b24f7d9ede3df4a98574da0da0c2c1a3504da09a265aba7d731245e263ca7a95a12b7946a660d822918393d4e5f990fb17f655ea7b9d73103a22f847d38f7321fa2f2c5e6922f13da263c5dc94f52b42406c59a8b33011e07447b68997119654c495c8fe30ede1db43b590791ea6264c1e791a92e9e264cba6974aae9f0874ba6974e9ee33dc47bf9530ae9f54c47f189910e764b2492b9607063e08047478362ae9b137c18d94f2ae97266435e8990ae9308fca495747a1820f044c989150eda54c47be929cae8b3c5c789907925725d0e9d18996ae8304ec0c4573f879202e41cb573d87925cee05c839aa843452cb9755ebabd65082b9cc3290725581626f92149ee73c5c7899733262a2ee4b9b8f732a624e8c4cb5587863e1f94ac3839a9ee709340e88fa71fc61db47b989930782013cb30907f2c0a069c173865722724e6ab9bd731131a2ccca549022ae6b44e410a5733a0565cc65848fc716153de65fe8c0f2d713db67b68f792a615cbe2b5885d0f915cb661b8ce9206e50fab95d4e119ad5ca64ca884f2e4f167c8cb572581720e62b91c7970f323e4ab90c4df0616130c83b8a1521595c7e7c8809906b55c7635c86bb1f255c6e81e822d292d5c6627f964ea05740ac81094a9166954ee4ca947f2a764512b8bc0391cd249eab8ac8bf148e2302b89d079227d5c460b5816d20bd5c3e0b4816720bd5c3608b82fd25215c2e7368e75056d5c267358e65056d5c1e2fc85f72b4a00fcb039238ac530e8cb14544b86f62114a2551c589ce4712b82c28f09ce53cab81c9910e3a48eab80c9910d7a48eab7fccdf23223382b7ec09b2dd95bee81b8c25186d5be666f96f7a8c63382b7ac98f00724a04b79ce731cd24942b78ce9b04155bbeada8d9eaddb0d6c502835cadd700cc7c856e9a0f248e2b0bd1db2c2d5b9e32b88c4adbf0f1418383a520da5b7caa856e5838a00e4180927ea5274af47479292adc726542cf96e2a06f4c9c81b51dda64e477281cd32720714cd699393349fc34c9c7f04fe5a64e3f92900d32724014c2e993930aadc726544a79140adc3250ca3256df81220d8aa25d44b1f295b7639d8690adb709f495356d9921e23b2b6bc3b313295b5643e890511d55b4e7518ea124f1) (ReplayFast.packedGroup 6 0x5f7e3af971c9e4f3ca42fc8f271e5e1a42bedc43308625f6a794cf291e661a42beecf3b22964eeab83d7071eee45a2bedc99906364f3aa17c3c5285d5f660a19286afaf0c1c7fb5793a5a25d84ac1545d932615ac42e8f4528b9560eac197930bed532e18f94caafab44c4a3f57d3a07a0afcb6757d1ae0e5144be7d6c107395f3622a84672f814936016924ca53f480498057b3af663e4a821c9932086289494f53c98aca4f22be5c7d91f2d4c4eb1489a305763b2c1cf501180664a2c16382b6a903438468354098dbe1b7445c4fb58ad258d2afdd321218956f676e95bc9da30acc15b8ed12bf556f6b1489a31d960e7299fc949132d445618d944ca0075b6c89c575fa4725494baf535bac0e4abab69c431085210d40e681cb22ce56148fb96cd254e46fc13e8fd7131a0f1404d8f6d09d20d8410696d3200a3e540a88e9326b649448919002ae9f119cbdc97c09efb3df4ba75683ad06445499f56c7a22a5b1ab98cf7d2e6256f2acdd1152b354c9eb4197311efa4c9c7da9409290240449898d4aa93f4454a4f5211ad064454908549b9efa5cc4a4d53ffa22a4ffa9fbd11527ed4766b4197311efa4c9c8ec5301ad064c029a0d68326814356b4190d4a5fb5cc497e530dad065cc47be932726193f96b988f7d1fc94806b988f7d240140beb988f7d205d4c0eb988f7d26054c46b418f7d2e624c9c988530bae625a0c7be930aa6335cc498c5305ae623df4982501bae623df480d5023ae62408a810d731204143f67be90fca5ff3df4b9892fea65b3df499653299efa4ca45f78c04a6d35a0c7be9731264e4da2850d1152141431688a90c4af935a0c67f57c79efa2fb2be2cf7d17d55f0eb418d00af8358a44d183b907395efeb4f89a31d5a070c10986590d295ef6483887311ea23b2bddd7610ce248e2bdcc23b036649e2868c8f510e61e4c86857b78d961b348a588eca7d3213c9f457958e3a48ccbca92d0af6b263439b916921eb43d492557b3a206195445c57b1932621742b292b4af5f09244d157ad92e221acbd5c77711855ea632c8ffca49b010494552c193324b044f9924caf4f26341e48392af4b0e2c1595113a2265c52bd1c73b0ac61a3abd0c39513aa0e72bcfd29924695e7632688cd2e295e6ebc7905eab9f58a4ae7579983a248ea9fac6f327e95e5e0479250af2b5d84bc9d45105655e464b89636af1f00cc0619366af1b3ccc349578b9f8e4ac2bc4c0332da22632bc3c0332da15e1642e9454af0748d41c95781878a4332bbfc98d0b8e21749f5945eaefb0eb49ec575d9efa5a0cb988fe526025cb4985548ba22a4c8ca454eab931e04ecac48eab03fd58f688a8d971ec23504af6954d2c7a527a835c55d0d5e5b72a9fd0792572295ca9f577bad1a4a02a8bd68d11ee545c4c751079292021c4ca57518ad63d149dd5759845e268ab61c87d24455c5e2b5890f0d2151f68199036ad571964347548990fa48dab47c6cb11165a3a7b9c999129657da7c3c8f510e6238a7f4c87d120e23b283ac56b20e941367498e752afd5dde1e691e2a6c3052c9cd572d99925644665532b9efa2fb49955775982a47faa9ad53513253db64cc887d24c1560e2fb8a210bf5502e7e385c72816435aba3c23704663e527b8cfc707260f142e3898c9efb2f840e88be2a99f301c60994ceaedf00e415a57799e0a264c2b495eaae4f26541ce83af2e4d5d16ba28f051e8226646fc97791a0e5dbc6a38f7d19c23dc46998e0d1e2e3c4cb4184df06365d1c27f8dcb2446560c4838cb522963c948cc88e91326332c32b902b180e3db4617899103a22f8478b8f1321be36ac3b797751a3a28e4b964f6daa624e8c4cb57479e82266418d97472e8a3c147b697792ede3dc40e8839d120e0ebc8cc91970cae4d82bb4c9911f9a5da4bbb57459eda5de4bb78f712e8a3d044cc831b2e8e3db4bbc8f7109fe0e741d78997209a465c46590ed0ed654c2ba2c90723323d547c988e11ed251fa7a0c90723323d54bbc89951e8252fc7be97452ee65d147f48cb52cca265a7f4c9912ef226547a087e9120e46647aa8fe929ba2c7c6178657180e07445f086bd17e64cb487d93311fc20c7ca5f902b264a4d3c5f68bff1826309c61d9039204a5d144998df70fca3474b418d071a8e3df46708f711a66383478b8f1321be36aca70933b21aa4d0c7c38ccb0eda558ca988ba72c9a4e8c5f58d991ea63dccae18c37206a4d4481b9309197a47748e591db1a0233a468a8cff1a52344469f8d252bda34ecaa695b51b66367c6e18daf26463704a444f879b563c5c78990df1ee234ccbbc89951e821f9468e8d072d0630bc48391990cae301c0e88be113221af45f9932d21f64cc47f0831f1eaa52fc8159325269e2fb45ff8c13184e30ec81c90251efa3384a70933b21aa4d0c66b8ced1a0234546948d3f1a8e57b47df93512e8a23b43f49583126637dcba386591eda3834a6e8f8713225de44ca8f410fd2241c8cc8f5529ba3c4c78b97452b065aaca5f97470cae19640e8947d087610cc7b68fa7132e4134ba988cb20f2263ca9895330eda49948919717202e44e42f396c3273551f66d58f171e26437c7b88d332ef226547a087e51a3a341cb418c2f120e466432b8c0703a22f844c886bd17e64cb487d93311fc20c7c8159325269e2fb45ff8c13184e30ec81c90251efa))) (q (ReplayFast.packedGroup 6 0x4e409f81ff1d9e40f2747d16509d22594a87809b1fe656341ae8139027e581c81e8e8f04013b3eb0395b29d93166c76456319292236c78f8f230d1e1c0c39e8fb12c613bde1c08f94aee713a426f9164a85b1af44a481d125921a3cb038f230402426c7db95a78ebe4502ae8c6bd17e64cb43638c0721f64cc46178fe1163e5ccc992934f2f8e2ffc5e096512f8a533c61d9039204a3d4c61b90372c1610a44cb98051996335c99c948f2f864d042328431086a10ccb2386cd0d9644cc6d5894910e607446cb89070fca482c4b2979d2e8a4594ae891cd263230bc87d9723196a351cbd09625241e32f4a2883ab0746341caa18cd32d3e3454a148ce9268a43f4be495c3206a34449a893091a56477469f93072bda4c04aa68f611b6634ec6e195b51b3e36bc6e091df21c64284a1590c5243e402c9b6936b26222e9c04d84df2b4d5746ae8909b2b925e744b287e5129250b482d859b2ee65e82ae4c5592b915dce1d292a4aff34edcbed86cd0d96265cbfd9133129221cc0e88fc71b2e10c421484350866241c4c6873b2ff25dcc77b831f120e5f6c4cb8873276e26347f8873b0d9a1b2c4a48fc708520e2c18d830722ca2584767966511da574cbbe82b311e623bc84d803f21f256543af959725a222cca3f87190d1e489cc014ef7aff64edc4cb97db10e63bdc21489971f8e5f6cbfd93b7300a332c4838873131a3fc42328431086a10ccb2397f90d9a1b2c89989491b2e5c8c7678cb52efa593cbe79801241e2c7c68383ab074652fcc0394a69def5994bbe8b1f241e32d42148fc7300a332c483898d1fe2119421884350866591cbfc86cb226625246cb9801297e593cbe797a31a0e0eac1d18659294d5dce4c98cc9229656e4b6690d12d7a15acb8b8f071f6a574cbd18cb52efa599c15b838b074a0eac1d18659163e3b7c0df91c11a0e52e4bb994a722d23bdc77991ad248d601e32c97a2b00b1b3436582c922965b348688fb5056d600e2ae8f969d9f0e2c483899710e63fc439d86cd0d9625240e88431085210d446d972305660aec72f8ff302724a6432c813f0d1e40f42ae85631f46426c7cb875f2ecd600666589072fb6265c43997fb276e26347f897f90782119421884350866591c39d913312923f1c6cb84293002119421884350866591cbfc93b7131a1cecbed86cd0d96265cbfd9133129221cc6cb8429120e236cb918cb52efa593cbe7920f163e341ca2883ab07465fc4a5386590d1e15742b1909b0ebe3b3c9355801acca32d4bbe920f163e5efc347865923b2574c1d283ab0746341ca5351d9931a1b34365909b2b2a565c7f188b322d2459492384df28315efe43996650d9a1b2c891855d0ac6426caca95971fc645a47cb907f1f46166c81e813b2fa13fc639d8997129223348c98ff10ac63d6484d875f25713b3e7a693a2a94f36ac6a386bd17e64cb43638c0721f64cc4a539325269e5f1c5ff8bb917825944be294cf266a3d4c61e9039204a4cf486a94e119ae33b4be18d151a3a34a49a495c326a2263439d94a9166607447e38c2f221230dc5d39037203632f481a8cd3261233a48ee97c9260e34449b993011a4a57b47b38d3d2a9a56d46d98d9f1b8636bc6e091df21c6522c8508df7285624b426f90a3218a5d1476784bf243e1574bdf900b225e2f2c8ec57f19e223c547f88f5929415fe69db898d0e765f6c35e86cd0d965fec4cb894910e607447e384290866241c3f297f912ca5e748b2974522d2400cb9197f12efa0e2c24d8fdd05660aec72f803f05c2417c96891390272581c0ff50038fca1b3436589492ba2426c2b195d32b9251441d29542afe3241cb9197cf28a20e94bf853b7afb61b1c36686cb2ff6265c43981d11f8e10c42148435120e115423384691326452cadc96cd1f324f244c680c1049a4e7c9db93b327724e6c7f99002a76f09349e28659028a3fcc91a92a71fc609f445c84e923114f269e485652c6a4b3c159818d03160eac1d1969f27355b3636586cd2296426c3b99594aff75fec4c856cb8d521abc7cb57e5931a264cbf28f552d955fee21884352ff6030406197ff2d995fee21984290862265cbed845f08c2114422e97fb09ce241c43986cb13261b348a5939921a21b1c4a481d11f8e10d44c696bd0e7615acb8b868f0cb24ebc9de916922d63b3c92390c1063e0e2c183809d1fba574c9db97f521355ffe09c9672afeb1d7ca3f53bd9e2e4814b3387e927793b3e4c6916922d6491c860809d073a083c76783ab2d3d5fee4c990d10d961b348a586c7129221cc0e88fc70fca5fe4bfd97f507160acc7da909b2ffb1d7c9bb57f5afea5e84a8783ab07465a7abfdc4e909ba495abfac149082a5fd2bfcc98d0e765f92bbfc98d0e765dfabfbd03d2ebf581c38f8eaaa643301ca678c3b2072538466b8ced2f8634546948d3f2bda55346d98dc326464284a1590c52642477c6e08daf1b3e56d469d8d251a225f246748cd3197a40dc61b8f531ef207d436a90fd245e5d7abfad2a724695fce78b8f1522d2491c512945aae8f306cba38c1cafe32634b17979d2a865fbe8b494bb0aba5fb65159246afd73d548a557e98ab65726ae48f92afcf4e8c46190e90eda193c7cb57e5931a264c42e856b248a3ceca2ed14b28b95f8e09c92989fa3263448390c1058a264c2b590b31fa25f72bf0c31b2175) (q (ReplayFast.packedGroup 6 0x10c4214916509d225948f697bd2efa241c439939907823f4c232964703a20e7c1d583a32d3e5efc04d94f32a96543c8b982112b1a0afc32c8fd70492581c15b8695296259148d757bf932e10d421984310852264c7e98fe911de23cc27481d110e6241c4c68ff12f7e1cec87c92470d1e0274b4d51af80723e528f6c3c1086210a42198fd3086a6084bfd94cb08ca591c36686cb03a2265c483972320220e4c1cb91ed1fe651441d583a302725f8cb4f8659235e265c39d942ca35f263404d958d0e0650b2c02d7fb086660142e397811319601618d84df300a46bc4cb8907304221ccc1a93992ff610c421484350866073c85184c1097e57443f587e91ff2532cb9c898d21823bd4a0b84552f9a5d3c9c493c920f25a747ea5417ad7a505c85e856b28a9574621984312ba2428c25f84c109be073cabb9805235e265c483982110e660d49cc89492ff610a421a9829132e241cc10887327325fec21484350866115423392bb300e4e249898fd503660864bdc8659259e4f5c83c9761013a026c93b91b1131a3e4c2b290170ba62642c14d35b3052026c1e291732b0a3f5cc055829b052241c4c692db217a15ac1c98f4305a24eeaa2ad4551ede45aa7a0d653235745cc89d55d1932e6084a8398058636265cc108933306a1b34bde86cb235e241c439939912925fec2188429086a10ccc14839507560e8c1d284df214612fcc02982103a2265c4838873273210a421a845508ce4e5cb4f82112d9a026c9e4898cb00b601426f8433120e117c228845d2ba246aac02d2bb2d9a60142b495c91f6a46acb3382b7078a39dcc0151ab931a4b6ca2a90bd0ad646ac9dd51af932e5fec2198993235e0c6cc108431085210cc4c9899710e62524496843528f23d04c1a84652c8e5fec80183c109be428c1cf83a32ba2264c1e08431085210cc7e98997304221cc4a4892d086a51e47a096652efa5feca658907131a42f47f895d32f7e476434751afb01e0f041c95833911e51faae8c09b22b9400e218842908663f4c4cb982110e610d4a3c96652efa2ee4483979d2006263459a83c92ba160d618d8907304260d44cb887311b65edc4a497fb086210d4219839530660e4c1d583a321823dc4bc0898d235e137c77a84552712073cb4f939b27ae05140d1809906aa513cafa51afad7a42f42b591af22d560d64c9831b306710ccbfd83c1072560c62cf8957215260be8a0875f29b951066658993196a483ca20582b9f3a452c2e6982b29b960b62e39781131960ae8259374b05351441ca582193320c6cc1058278eee5e42c12c5ad2cb56086c1081cf1331608e15392ceb04310c421992c309be2662c0fd3192c61607682d859b22895e9e2e397a6b03715a480b58198d861b148a595a322e24dd2c0bd451072d605696781c31da14dd63af9374b027477ca4553e98b3e4fa2764d69f04255fee4cb97fb1d920c7c18d937cb023570c9a8580f863e0c6c9be545da8ba264ab69c86110b2430a8dfc0d3237d3b267648990b01b44e41074ec9932e3b244a497fb1f8e10a421a950724764d6c38f980d13aa030c8fb95851fae1cd404d96f52da6137c2748f6cada710c42148435086645ccc05913b22725b4c0d3820cb01b3f1cbfd91f71319602e0e790a3042244ec0f58e6eb01350e47ca94a79a620dec699580791ea1e4c476507588be264c2098417116a5a1c4c6873b20e9541e3f295069d9310cc21893ceac6343f4a3b9730a91b332c4c98cbf19a65232be8c85f24bd5f9e7898f172fcd517ea2d945ea37f034491c58019b8636bcb0f948aaa3334c469994392a3244baabacf111e2a5f9abfcc59528b15feebfd8990a76f3b141ae54d38eca4502ae9c98d22d2158cae994d3248e51441d2854b1e923e5abedc9970ec65d9a95dc75f0ee64aeabfdc9972ff644cc6d597db129221cc7e38d97085210d448386cb0d7a1b1c3668bf3180e4cb487d9331276e2ee4bfc80b913aa30bc58f8fe12e664c949a78bc12f8e59445ff97c5299e3d4c61d8c37207240dc812960b2aea5fe406189d52fb61b3436386bd0d9607447e38997085260041c58e8f2e465ef2c00d7f913aa02e49db8bb92fb61b3436597fb132e252443981d11f8e10c421484350866241cc008429132e3f1cbed93b7300a10c421a84332ff2275405c86cd0d96252443981d1120e1cec8848ff12592581c8df923502724a6493c865920d61a3c2b185ff213652fc3af97bf11b65c8c93597d10b364e8ac00cb352ba2026c8df923502724a6432c813f30021fa449494bf2f4259b445c94511fc60d8c196963111da57244478ec92745600604d894910e6241cbb996872a9645cc7f182bf216a600436386cd0d960744b9182b70576589401c9451227644e47eb942cb003599447682b70576223c01c83a51dee51faabac9931992452cadc96cd21a2335c5d38f070ad23ed465a9339262a5724b3382b3056e0e9465e8e7728a20e2c68391cb19a6351c86a97c31a2a600c3f28933125234746fb97451a524d24ae193512aea44bc7cb8d3f1f4657b4aa68db31b86522c8ef8dc11b5e367cada8d3b1a4a3444be494fb19d24774670930905f640d4a7a90fcaaeb1aa4aba58038d8e25240e8959701365dcc8b996a322723e54751950eab2f5e74767d62f2a853a3e18f82bb1fba0afc17091391d1e128c24d905f2a1e) (ReplayFast.packedGroup 6 0x3a3e15d89bb05715efe47994cd2186257c4604fe9a60a4772ae9c09d21714ef64358996b007030404b924ea7f74d44aa693fb27ed4ede44790eea0eb026c8d556679fc60d6aae4c86b120a52129fed1a7132d5f5e04d969f049208327a8cdbb119e36f2bc9cfd70e6a54244f7809b041945be05c91e0a80721cc9cc54819a263494b1d94811a75429632a95d6a37b598c7c98565202d3ec64358fb0a8e7253ca3956b780624d9a7d8c9492a39550604d95409cbf598c82e537b9f2616ac9bd505d8e7647dc51c8fcca40348049079300a8bb26344c9945d0ad6217482e552190fa2594a904fefa60e4c0288cd12328014cfe3ec9042abbf0eb415957fb8ec6229a7fcd5ff132d57de4cc894f2bed5ec68a597b0afe310ccbf88fc71ff226644c885c72f022632c07c73d24bd47b631c914aad83514442796c1302d3fe64c88ff92fe23f1c21985c7131a17341e28997072647b4c074ff9afe23f1c21989910b8e26347fc97fb131e1c7c43e958f2bbe07440e7933f24a5577ebf889910b8e26342e68fc70866577c1e283932232265aac7c9910d8e563a88cd6cd301d577ebf88fc7086626442e3898d1ff221f4bfd89071326502c1e497a7302e577c4c889932816263c2e38fc7131a0f24c0b8ff90e3e17347eb958522323fbcbc08e5f1246265c4c788f723761d7c7d88f4d22823e5c2eb96b7237a1a748524e5f90fa4cfc92b55dfaf02026c7fd8e6700960b2c7f98f9d29ba577c4b284e906ba44ec1bd9513132d577e99f9256af7b4c9c9888d1d24164daaab1d3c5231142964ac896121495fc6bfd898f2fe2264488d871f255e1b34ab197f12ff6263cbde884f085251447ee887d13221c7c7e682bb0566577c428884d08665f3c17082c5063e605c884872f0e7a397c4c690a5128a500c957913903a2128c82f95b31efe5392ab1c993229656e44cb4f6f811e3e52a01c95924ad42964c790a528055ef6bfd898f2f7a1c7c4c857bda4765fec4c797bd2fe23dbcab1890713221b347ef9399132d3dbe48388df11b65edc4c857bda4765fc421a8433086210a44c9947910fa5fec4c797bd063e1fa45288929289a5d144c8909b0a9a3d2c92092bf132d5ef6bde97fb131e264c21984292fe2264488d86cd2e463dbcb27916f0b363d2cbc9854d1ea25f5c84d516f931e236c8b7949caf7b5fc443e97fb131e241c9cc8996afaf3d8c95553c98aa6184c96856418d8e59027b7d1e1075a0344159526f931e23dc93752299fde3e5c2ae9228a7df5e84be793ef13254a6e3b687d9253958b6781962ca0a30c6c82854cb932247ceb8e9702afe32664218843306364f3ac12c6c53049530e4ae89a4a91b3e8c9d15631931e233431e97151eae3c72b28c663233545be4c7869f0aa645bac02c1d1255d5f9e51b97e6b04330bcbb1581f9772607abfdd7fb30426014b289631132210cc7fc898d0e6e56128c7c56b231e452a796cf2d0bed58c6c109805132e26444a488732a3959463638990b00b60144c84f73877a0e8c1cb5647a06a4c22c02cc07132e60844a488732ff610ccc028df72c8e17342e3898d166a3fe4810937d1ee6495c992870521362fcc617875f21f647b45dc8bc12ca25f147a98c37206e5b342e38b3520424c949a797c717fe304c6138c3b2072582c5dc932d26623f8481298212ff610cc4c68ff91a8e28bc4cb894910e6365c2188429086a264c66594792f4e0f24a058cd71b56605c6839339291e44cc4b2914121aa5f0c68e85db0baa345458f8b4b1a524c649a496312b8640d49a8930923ba5234be48d1126e63494af6954d1b66370ca4591df1b8236bc6cf95b51a7634f46989439294e3d9c1a494f5298623dc47a8ba7196a5df458f930aa98725844c989971292530c93597f12c1222b48f95647aff660144cb98212c8e4df42198ff923ee26328f6c4692d9a264ab23d821132e21ccbfd8429086a10cc48381d10d961b34b23914b273247b4c03831f1ff2532ca5f8393131a430477a8565256a4a6cb1a8f6f056e3b749e496bd0e7645aa8f6d7fb3042591c4cb88731292601492b91ed2fae259436686cb22965ef421983c527fa605c04d84e9120e4e640e88431085210d495d96cd1f3215a4ae48fb52d46599c15b8e7720ea3fccbf1813f276e3e5283ac3c520ea600a9dbcebd276d5f5ec10899710e62524c02925723da1b343659647229613a448388ed11de23cc9cc81d12ff610a421a8433131a5af439d856b2e2e1a3c32c89652fae4ebc9de95d322d245ac84d9247218221843af9595013a51fc7f1912906b947b6c1084e9132e591c48388730d9a1b2c8a5939903a25fec214843508aa119cb6693c9131a026c1e29215049a068c9275647b0421af45f9932d180e43ec99881d1300a37dc4cb88732ff6365c2188429086a10cc483899319963f4cb23947908ca532c5dc8dab22ca44cc4b0896509d234741e091ed27325ef47f48ba7196a5df480888f311de40b490793fd163e4d3c5e08d072e665f1cb28931517fe5f14a678f53266a30f499b9039267a538486a8cd719da5f0c68a8d2926925efc7f981392fc61964c0b8e8f132e25247f8873b2e0e1a3c2cd855d0ac63e5c84d876328e13a3e4c6809b185e3a3c1d583a31a8e5a7cae1958d26a2581c38c820103fe47ec7db9320af7f265cc1084332ff6264ca659805086a))))) (q (q (q (ReplayFast.packedGroup 6 0x2384b46973922724664126809b2c1e085c0ca814502825e1c91a97cd1f2146664c685c70e6e561437186e70dca46647b288c12b4623347919626abef58a476a8e8eb0bb26445d3902d269e4cacbe38b1f2e665934be28c012666241cc2e95f7219e488cc1455f7933221f491188e1246e57dc65a8c07299e3d4c99a8c3d266e40e4a70984d0f361e7484d8ff8b09b5cccb2697c51ea6351c4c98ccb2c9e483c66b8d07267a33b486a97c3185e37dc6e58c37206e5104be4984cb0530c6c26f90cf30ba264448388e11ee260a4c2d902f21820f1484e898d0e7615ac8fb8f3b307940be4cb831b039e137c86788e911de23cc8998cb5185e2e9c816934f2f8e2c7cb99964d2f8a3004c2a94cf187640e4a708c0711c21e747b8879b23e63d4c61b903726564ccc7f093372d1a351c6d58d1d1b960e74c2f83ab074a56147e68d072d9a1c646fc902f1b2e3eccc315829863661744c88907039e137c8678f7111d25a3465a8d47174e40b49a797c7163e5cccb2697c51802372c4c983c12c9e30bcc2a8c07299e617c61d8fcd20721c74a7089971a0e264c9078ccb196a2e9c816934f26565f1cb99964d2f8a30049998c2f1fc24cdc99e90d519ae33b4be18d151a3a34a49a48f53186e40dca2097c926e657b47df84df039e43ec5dc93151b56263c89993cb30524d44c2c930923ba4c1c98094812b6a40746d98dc3263a438c850942b218a487c98d8dc11b5e365c6cf5863a3f65a0ac30c73b2bd161764c8985d30c261744c8898f219e488cc3190c1070e0f14747898d0e76171c2b595851e8a3f42c31c99730ba241c4c8831b039e137c86788e10f3a23a4b46922330aa617cac296cd30ba241c4c8831b039e137c86788e10f3a1e6cc2a922311d25a34c2f8eef30b632d427b8d471b9637e48175861933221f49d8879b0f3a426caff8996b0bf3f5c39d9075131a5c24b859504a05f2e9c816934f26565f1c58f97332c9a5f146009333185e3f8499b94cf187640e4a708cc919ae4ce460390fb17725614b8e8f53186e40dc65e91cb19a65f0c9a0984d2f9233a48178ce12b26566404d87a52d3e5aaac2dc3c1059a1edc3d994f306b6027484b585d963e5ccc5d389911a8e40b49a7932b2f8e5934be28c012666372c4c98ccb30ba433c911985ab0bb26646fb887d246e57dc9118c07299e3d4c65a9335187a483c99b9039267a538466b8ced2f864d046178c37206e5104be4984cb0af43f481a4edf860e60468369186ac3707fc11d95ceb0b7241c4c89855163e372c9de88e92d1a265c4c983c10636263cb9c84f71dde351c89981cf09be41d45d3902d269e4cacbe397332c9a5f146009333185e3f84a678c3b207240946658993241e4cf465a94e119ae33b4be19341180e43ec5dc93151b5634744c78d9730b6301c4c98f792c3643f48c3981117962f34a288edf0386615c747585b986e40dca2097c91a2e61346948df926924dcc4a495c32bda61649a8954d261236cc8ee8dc3260e4c7498090e329024284ada90291b3e40ec6d790c51b824c6c90f50759fae1cec83a585989be5ccc5d38bb9262a263cac286bd125a5d145f99435239a40d4b9890fd16665ee414094f2b0af52c481e58558e6a561437393bd298e2382c29c3c1078a264cb21898cb0a31cd4ac286c30d8a440c8f5584f9a6234cca1c944ab09b36ac4cb8d97226642f2a44d48913315fce2d297f2b0974c6cc24d21f2189611e98396f9260140be5d3898f205e33a2c22d4cd11d1610e65f8cd2a897212ca2558418b36212c8a2583fa1f2491ac1ed14b0ca61a3ab55d6ab041d40be66f8ce129f60bec3ec97b9205d60ee81a9762b07356d465e8d3b306f334c69291d999d25f2468854d39292534a7a4c98d0c223d2492356659096201a91cd713247140be81791dca0070b343d994dea77700cc96753ff9326483c6658cb5174e40b49a7932b2f8e2c7cb99964d2f8a30049998c2f1fc24cdc99e93411a3a263c59997311ef230dc81b94412f92345c9ff8d291bf24d249b995c32bda4d44aa68db31b864c7487190a12856431490f931b1b8236bc6cf95b529024c0498391dd261240d45f9871d2e013d0e22689a2a5b741fc826835cb017264c14082e120fd40be8179308af732f2c5e694f51f465b2ac14c4df1b2e4f346838cb51bf234744c98ccb241e4cf466b90d519da4844be18cd3305232f47298e57206e53d461b90fd1ef14c4e04c8f90b05337e468e917b1b2e130c9ff8d072f923454a208d29206e4d2461b95c32c364d44c0493f7aa9e4fdaa2ac991225b1cd4ac2542daa9a37e4a16581193260f0468e9809230e4d0cc08912ca17b347468b95d0a25b602468e906d1a0e34546948d3f2bda55346d98dc3263a438ca4590a11bf240a44a4903b225a431461b921f206e4c6ca208dc12f9236bc6888d9f1a4a56da896cc071ef23d4c87e859f283e50a48a28f772259461e1b283610502461ab4ecc37206d586e72c8e5d2c3653d461290fd17fa303aba7c07b25195f3604c92df22e601ec7ca5417850e0d6abe9c17702765f4c15b573980720b9c15b502f963e263459994a9205d5746694934926e6570caf69351306b5534a16cdb31b864c74a45569b850e4a9a8d7c4d1097e45eaaa5d6cf20794c867f1907ea8e30904b5a570780720b9c15c4ff1a8825f2283ad0751319) (ReplayFast.packedGroup 6 0x45a4b038fa70ec6211495584c3074a456c7ee9656aff31d8c40358159ec651fac39c907131e47a4c3389971322616426d987306364e3c0e794d930da264cbf5898f120e265cc2c89930f361e74c3881cf29b20c6c9c784db30be561484d92cb20c2130425f8eef082e263cb43971f131a00ccc0a9716afd743041e2909d131a1cec2e391f70ad63cecbf5868eb0e31cd4c38586d931e0a3c1e097392e0a61b4bfc9075131a581c2e38fccb0e710348f4518fac0e5da2bfcd687131a171cbfc916330da463c4c9586d931e0f04b8f96cf30d961c6ad19584b0df00ecaef586d80660adca78903cb0d70f141cd55f7abee083c1dc969eb0d345c447457899f365fe4bc48f90b0cf5a3448393bd11d161965ea97c49fa34ebc81e585991ca295c470566bad1a59ac4745863963e2e9c4c790fd2e62507c8e6571f9fe65c7a801c4e729b2400a895c2e129dd58564cc88732c295c2ea8c95b6a17b0c8c85e54d982725362ad7d5ed1a765534ada949ea1b7130c86d5003851e3fcca29971eadef48145e653f7a08e578c7c8521199d25f22c16c24d1ff560fe46488c7131a1cec2b5923d1e8a3fae7f593a29d8f0bdcb4f4fc1a62a43f2c2ec1d303ae3e428f4d1e930b956f61239274abcf3a1c74a9538a3d3241c9de9220a8b30c6ca26585d931e4ef4c2e803b120e23a4b4695dea45b130c68355599a6234ccc04837f06ee5562944c2e125116176483985d245a516418d84df23d2220c43e90baa45b266443e9220a3d361744839220a17b025c1ad57f98d8a5fe2ae4c7932b916176c2e8991217a47a28ebc9ef04195a0e0e5968b828a48528f4c907132e47a44c9968b07822704c054fb1878a48d41c9502f8d8e561285ed85d0342516426f831b132e4f2c0e790bd1992365c81793bd30ba26446a38b1f120e3ec4b41945906360e94bd08991063651642618b1f30ba4ef481790bd19923ec426f81cf131e0e94483839d1d1e430477a83b91dba11ec240847d26ba475c91689dd2bce5a7c9eb809d213948b64c783a5073a3bd41dc8edd245a42544c685c7279a265cac4960704760904ade8fc12d3e41ec1a388cf1d8e020421280c5278a3e64b6693a0ad07341cb4183c5049a581404d96872b5a44f432c8ff906c23f8c7d088bf2a364e8c2cd92a52f415a0e65a8ba7205a4d3c99597c7163e5cccb2697c518024ccca679335266e301c6649133131e50ec6d58dcb2e6e43f47bc8c3d20725384b418c2f186d5a0e81b96831bf206ac9d8879b131a171c0d3873b0ad652b49d8820b11e623bc3ce809d307e5972916c3a5036a06340c581b1245a4e6c0f195e72d3d3ec64cb831b1f6237e49e690ab279e341c26f81cf0636351c4c7982d24220f14126809b2f025a1c061917301823adc7c88139028a085c10e81e527025622908d0fb132e44cc6cb8cb5131e50ec5d3902d269e4cacbe397332c9a5f1460093331b56241c6e5898d2e6e1cdc87e8bfd2eea4cd499b921120f204ec0fa8bf3261e309461e903929c2335c99c90d527ee55d4466856b12da257c377919b248e23ccb7b5211996a2e9c816934f26565f1cb99964d2f8a3004999898f28765cdc87e8bfd2eea4cd499b91331b5648446128c3d20725384b419037185e30dab7bc8ef28c94846b99964d2f8a263ca1d8ba72e6e43f45fe930f17e607c40c99588aaaf48d4aab568399ae4ce486a8cb51a3a32f4b418cd31a6234cc908884b19be335c99c90d5196a347465e968319a650e4b7b9210b05b3f1cc1653f79a3a52e4a8c8ced26865f0cae18d1526a234a49fb50bda8b2593c4c7985d063640bc16684df078243347e38991073a51441d584750746265c0e7845b2d3e5d2cb8493bd217a0c6c16684df2d0e26341e089070e6e23843db9002a17b116c1d183ab08ea58a49cb81a71fa95c2625f837f228a3edc2cf93ff83f627740fe519987460eac4c796292cbe08ecac4502f89be0c6c4c9945907820e741d590cd1f8e61744e0980b241e11d422d8ccb131e4ef465a89911a8e2e9c816934f2f8e2c7cb99964d2f8a30046d58dcb132e365c899902f2e725d1c0e78c2f2332301ca6795f71876026c81c898d29c252a49ff502fa77a241cb4688e8a7ff4ffc66b8ced2f8560a687e8bfca8b351644c889073052265c8f4c99910fa57fc36686cb23d160a6a2c899130ba264c1e089c130165a2e4cc887d246e265caff977303a25a2aa2cc90728b2433c9105459996a30bc5d3902d269e5f1c58f97332c9a5f146009459299e30ec81c94e1180e60a426f81cf21f6263c9de84f706363bbcc2e943b1322351c48388e92d1a40bc470879d0f36265c8998d97205a4d3c99597c718024ccc6178fe1266e36ac6e5809b2e6e43f47bc8c37206e32f48e58cd92f864ce49a097092d9a5c746fc8bf3217a40d4be4930923ba476cad75709931a171c8fb502fa7ae40bc7fc95f72e125c2c01c912aa05f0e1c1dc8e8f1dba5a7a7fcd3d72f6745cc89c55f7a7ae0d8410c821f2bee5a7aa2cd82909be4ef418d8991120e5164470879b0f3a568cac287370dd62634bd98fe32d0d51662e585950d8a5164b2d898d0dde1bb4b43984d9fc622e2c14c4df039e4ef4c2e899307822704c05968b09be073c9de831b23315a2e0d581a7034252b4b459627ad1a4e7a8ccc993078261744e0980b131e2644483899711d2)) (q (ReplayFast.packedGroup 6 0x4e8cb8a88c30c9e1dbc8b458cb861e0e94be758859a2662147b058c99a56621468858c7a2b6130cb2b58c589be558ac61c993207a3e5413d907eb18359acc3758bf8b4e4ab2858c5ab216162f646390c323ce21348a258bb8ca64beabf6c98d22d25fb48b558b99b56265c6cb913327f562de3a297d0b16b43f498758359b5644cc9a88d97306962ce1879624b163158c347589f9326452cc4f53b7911a4edac57d68d2d2262b64358996b15744ccb6358a992e21dd443f9636b14f208c41096b2b14b203440796b2b1471dbcc50c763256d627e4c987772f093f667ec900ca35b46b4347527ba4f226dc93d589d878250dac4dd64d2f89626692d8a31255d625e67597c8b12b171c82e523189b60c6c4c69687051a0f1404d960503b2076c91a923129ad624e3ce879b2e3948ce4269232b1231cd4ac2520da41a3092c47c3ad05796236775988b9dca268a77bd1211ded62261839887874a0e6ac42d64f1a0d552e147954ab10715749235881969604645a45463a1c64c6c850921f2052431481d530ba6164c045a58b492b42337c670862328c561fe38e94dd255d584eb319612b0fb06d493f4f219f263c84347582db05a2632906d20d180d3b4676891dcb0f74a0c83c913eaa8355044c6533f8eda4cfac3ccb1f174e263c4c68b3329525cc2c3bc8cb0eda230ab9dc3c52e7561d61e2952ea0eb093492752ab80660adac39cf191e263c5ca645725878a5c92969d01d1b655e267e385c72ee20e4abfcc7d905f642f68ee97b91da3615c9844f7d99d2337c5d3898f2c2e33a48ee8ce126121f6417d97b92605429635990a4b0c72c7c5d3986321fa3e9c7be585b996a264c665920f1fdd600ea0f94b89f7b2e9c4c796171f7a477478a8f1726124734b9890349f7b2e9c4c7961719d2477466f8ce12612518c81a95a12e615f2e66f8ce12d765f2a9b0d1dd2c2f32d4b0b4f2d9e5a17caa7dc4d120ed5646be4959129f54b6e4c6809b078a139c4c9828f2c1e5c7c91a804b25b64362c36ccd324215faebf58907219e4882a42c88329095e96c2c8996a0233f1c7e454d9a1f63092beac4a7092e07e2b6fcfc71f9140ce48388732441400e3cc95a2a8f734c4699837706fe268abf0c99909b65f82b0acfa51f295216a4289969fab091c7ea51e9a46a5e02afbcc3b20715fae48397eb133257dc43e88e0b0cf36ec4678dbcabef265cafb898d174e40b49a7932b2f8e263cc33986f163e5cccb2697c518024cccbf58df71332264465a91e91a3a372c9be961503a2139c36686cb0d7a301ca67969922963d4c04d93351a8e264c6658c3d266e0a3c9079739207251ec99e980929c2341c86a934319ae33b4be18d151a5234fcaf68fbf185e30dc81b94412f9234446928d3b2b6a4074a4f55f7932e263cc33986f132252a45d3902d269e4cacbe38b1f2e665934be28c0126665fac6fb8999196a47a49be9615129221cc27386cd0d961af460394cf24ae452c5f98f53266a264c6658c3d266e0a3c238920f07825ce481c8bb9267a538498a8cd719da5f0c9a095f71ec6400c819903521fa5cc45e58bcd283e50a45998173037e5b7c04d97d4a0671b2c366914b132630bc9078d47199643ec65a8d1d1b9640cc81b94412f92345c694934926e657b47df930923ba4c1c98094812b6a4074a4f5003a3d22644c3397eb13324df4439894924ae57dc7cf86cb0d9a452c4c984e703a210341e08471131e241c80194d900664044bd2986cabef1b2c366914b132611c4483909b116a5e8abf5c907132e5facc2c518f8d621c74958544b8702512abf5d1e92fd611c44c9846f13c6116426d98671322263c3cd879d0636463c1e283b9131a60540e7985f2bee5a7c04c9361031a4e5c25f8fbd07fa4e3c9dc81992775463e8f4899130ce5fac4c7847113260c6c3ce879b08de278c22c84db231e05840b18199033a600cc0a81cf30b64d847ea80391fba087c1d58ed0b0070c6c4c69803217a5fe28c7c98f30ce47a4bf584711326264418d879d0f36278c4cb84db273e463c18d89e3120e568cac287370e5a1ce44c69787217a4e3cc2e978727663e4491a9789012e4a348e3839b30d24b4c7db83af30e645128c7c1cf2c0a3fe44c680990b8e278c0e79605131a136c4c781ab0326463c8fb8213259e49e484d81eb00665f4ac2fc4f7075651c2c0ad5a30e6e5612bfcd38f1f21616e8c282131faa0a1410f974b2c523b1474757d3a70a55c2c39c8431092533285ec4db081242f49c257eb931e47a4c3389971322241cc2c81cf2fd632d45d3902d269e4cacbe3898f30ce241c8f4899713226164c378b1f2e665934be28c01266661cc6178fe1266e073c18d84db1a3a372c147920f07825ce4a3697d306b65b3c04e8d9721f65a1cc2d898d1666332c39d94a90b8e4cf4ac297311f9a41745fe960717e65dd49878c3b184a40e461b94e1206e335ca20948f2f925f0c68b93411a524d249b9934d2ff21cec10386e3040207fc347833b22fa3c8c2ae95a328966052bfccc07206a4c248ee930726025204806954d1a8e56d4a4f8df912925fe48918f230aba41fc84d944b207a3d8c8ad947eaff326348c992471e52178c2ef916928965fe2bf5c9930f361e74bf5987113260c6c4cb84db30be5614b8e841706365a1cba5835b131a0274b5e856b0b8e491c7e685e30bbe) (q (ReplayFast.packedGroup 6 0x32f48e597c3132e23846a3920b1b96341cc188d1517e64d1481a930923ba585cbe48d111a5634fcaf68fbf306a1e6ca895113861e621ac1ac5cd31a637e4c1a520da41a3de2c6dd8db132d591e8ee98792c8d636e4c897eb31b6241c4c798af295a617c8898a29075e519c7478fdd00663b7423b847f090647549af91f31d8e13ec77a831b073947ce4c988e10f361e748f981cf31a66144479979d31ba232cbbf84df0136543cac686592c0e1c647fe98bd0986436c74d816f1d564012c5ec96b3179444e65a8ba7205a4d3c99597c7163e5cccb2697c518024ccc6178fe1266e2644c6d8993120e23843ce9851299e30ec81c94e11992335c99c879b23e6301c7a98c37206e32f48e597c32682334cbf598d3295a444c18783a51f7a13ec77990ac9f7b32d45d3902d269e4cacbe38b1f2e665934be28c01266630bc7f093371322636c4c9890711c21e74c2894cf187640e4a708cc919ae4ce43cd91f3180e3d4c61b9037197a472cbe1934119a6263cc57985f21f6073c5f997eb31a637e4a568d472f3a482c6e594671d1e3f74bb08edd1f7a5f2468b93451d8e6374447888d1b2e635cae196bb306a503487d81cf180e33244c98c2f17722e9c58f9733262a263c6958d1309be4c0498391dd261240d4c3c986321fa2cd45e58bcd0ad647dcb1096a32409444e470879d0f36351cbce920b1a0e444c68a8833268a5f2c9089596aa8f34acaa354c9af3a416c8a2859b0b2a5324329914ab1af416c9d1859b100d63764c987772e2a230c32c865312e6543cc684ec79d8e44e27decb1f19d23ef4be596211669551e69f95ed1f7e62e2c6dcba7163e5ccc6178bb9262a2644bf58907315e2384a5698db0eea3d8caa388ef11e6167c38e979512ae3f3439e872f226e479c461880712ba6372aa3d547075e635c4c798af2e723a3c1709139058a0ba476e946700665d849058cb5174e40b49a7932b2f8e2c7cb99964d2f8a30049998c2f1fc24cdc907890711c21e6c665933d3152533c61d903929c2335c67697c32682301c7a98c37206e5104be48d17268a43ec0e78bf3295a351cbce8bb9262a3bbc507847907361204241935d26be586c7d198a3285243f481a930923ba616c6898d2b1a7e57b47df8ea31bf2259424f8f650cb26362c6bc31b2f9d551e907890711c21e6c6658cb5163e5cccb2697c5174e40b49a797c718025facc5494cf187640e4a708cd719da5f0c6038f53186e40dca2097c91a2e4cac9998fe1266e4cf49a0898f315e351ca89954709f6632ac6dd8af31b6635c1d7831b2f9d635ebf5920b196a2e9c816934f26565f1c58f97332c9a5f146009333185e3f8499b920f120e26446a398af295a635cc2a94cf187640e4a70933b180e3d4c61b9037197a472cbe1934131b6632c6838d15268a2fcc87d81cf17724c54c6a9429319243f4be4903526124d82c64d1331b56482cc648d3f1a8e57b47df935121f62ee458f9733262a50a487e9035261247744708dcb2b2e1e74c2d98851a7656d480e8db31b864c7487190a12856431490f931b1b8236bc6cb8d9eaa27482c9a290fb17e662a460391331b56372c6838d111a5634fcaf68fbf26a2544ca1490fd206a4c248ee985b1ec234ecada901d1b66370c98e90e3214240a481d90c5243e365ca2155139a0e5e748998dab1b96416ca898df91b2e5b1ac6ec84d2999636e65a8ba7205a4d3c99597c7163e5cccb2697c518024ccc6178fe1266e483c483898f13225fac6a398af295a635cc2a94cf187640e4a70933b180e3d4c61b9037197a472cbe1934130be43ec0e78bf311c25e745dc93152416372c7778a0f31b60ebca338e8f2ec200cc76e82e305d20b1416484792d3e0e6ca20848109065f249ae935f1a2e4d14b0d8fa3314650a487e903526124774c2d8d131a5634fcaf68fbf31ba3c8c7518df92a0e127cc6c96a30cb25e8c4c658ddb1a637e4c1a58db9dde32d45d3902d269e4cacbe38b1f2e665934be28c01266630bc7f09337241e241c4c789912fd6351cc5794ad31ae6154a678c3b2072538499d8c071ea630dc81b8cbd23965f0c9a090fb039e2fcc470913317724c546d5920b1b966354a1490fd206a4c248ee96172f92345c9a295471a0e565c688879d1a56616c69f8f612bda34ec7df95b526a240746d98dc3263a438c85090292076431490f931b1b8236bc6cb8d9e9d47372cc1a561b931e6154171985f2d3e073c479903d0276586cc6c8659027e3a8cb8a816f2b12581c96492d10e7a44dac6cd50f041e39f4062561bb0be073c269848f2c35551ec57985f039e5ce41d284c328ce3a3cbb08edd05c60b84b4f98c72c0e2774aa385f2ab2f634c6fc920b1b96341c6888d2b1a7e57b47df9834b1ab2c7cb99964d2f8a3d4c61b9037295a241c47097eb2f3a44cc6d58dcb20b663541d28d072b2e444c68a89490f3a37e46cb944131b16356bf598d5131d6366be496c6a22745149db85952225635e47788f311c21c748f997952e06255c7e68f1f0e7a1cbca93913723ce2134a66895d0da63ebac6ad4671d1e5d84174905b31463e8c2cd8f4b207a4514b03915ab147416c9d198a31f2d634e84d9506b1a3263439d945cb19f41e40fc57ef931a3c4cbf74ff7861e3fdac66c99711ea1d9489f57b193261ddcbd85467b15e0acaa2dc98d0b5e25c4a2d924b28ce) (ReplayFast.packedGroup 6 0x5c2487d8c07174e40b49a78bf317fe304c61395f729c24ca49989029039e263c9de899709ba283c27b89912fd6241c6e58eef1326332c2388457241e5d6466b8bb9267a33b4c6d8bc12f8640ac889839b262a0e8cbe2969f17f6474424b887325d223cc477922d2f5d47464c9975923a2265a916c73b0b8e47dc7e6892d2c0e1c64be881fd23ce3edc8a257af931a1064a8755439e2a3c3caa158199326115c0e784dd2d32543c8bb840b011e4574ab8570993225c24358912cae132644bf59825120e265cb8497a50f3a1e6cc0c9815131a452c8b8986911e623bcac2872d0dd21ce493b91e7112e2264a3f83a530d55c264c797eb277a26444cb8a0f09ee241c777899313fe11c422b8735039e561436186c52e12171c8b18fcd0e321c94bac911331b60e6c1d1969f0dce1b8cbe897a322e24ba447791e7228a54ec7db917d03f95c264c9898f131a0f2488998db07360e8c26d969f0dc6026c347836722465c24bd78ffab04b172cc1251d1981e365c6fc8993241e115c6658d47185e283c27b8cb524163bbc88998db0736341c1d197c723a24d1461295c32d3a32f466992111a2234acb1e985b2ec640d487e8bcb179a507ca1481c31d9e58a48be84cf081a4b2abacc2c5070e3a3a8e8cc1b183a4744bac559b9bf2344cacd8d2b245a41dab7bd6f717954fbe328868ea95b36ec4678dbcb1532f2cb658bccab5f3444ad750cd87824332bcac3c92683417c1c95025875e605c1628e8ea8a70c94a2957e98b9a3c0cbf457f3afe62632acacf071e1a5652b20c71f2c815a9678686c92d494cd699a90249fc33f848125337a66a4cda814cfe1266d42868509028a063428481857c3af864d02a2dd7c31a2d5f1ebe18d149f973f2cbe3534fa69e5f1a81ccc3d20715f165eb97c4b1870c6cbc45613ac262642c38d8711321397e72f8990af4f3f1cbd35895b12a264299fd33f1325534ea698994a35f46bc4cc50dba1b626628c7d18f1321417682e8990a3331af44c852bb90de4aea9bac7e326e958b6782962cad1f5a3c4cc5785af0a264abddc44f2f755de67819778ae435c844cc55db9e2a576a84fc36f09ce0c1c1e08093051e0d9aaf1ce4b2bc54e769ce8994a14b21c4852585f889a617ab5bc0b72d6d4fa69f48994aa7f54fc4cb5691ad1a5a42b00d6011319493e36188710caa4b82a40d481239d48b6916963ca97b56d47b08d3aa80315a439a9400a77b4ef44358996a9d72634a7594bcaa5b2634085952ca5cb01f497253bd920e48849de53f9a11e4fe2c18d1372542430a9ded3bd30625fac4cc896522ca265a8a7c081229d3f9e18d8fb0b0d70c6cc354ef5931e05849bf53f18b5a4fc2a27c0c12e9f022cba7559f90a2567aaa3cdf92a8d53260b181611f2162be26f8210ab5f34fc69295aeb0ab0eb49b18a0f2e7d609e66b8cecaf0f058cbc35467810a4b1a8eed7ed22d21c0c96853059326483c6658cb5260a4774c2d8d13185e4da2bcbc7250e32430aad5c98d2b565e5ac10cd2b1a266084c2d5831931e60c401d83ad28cd60c648388e1132e5facc188993304e61540d381ab131e073cc5797eb132260c44c99827120e61540e7979d034e0ebc1d294c91e265814bbf58af9d1e3b74c578fdd30be513c76e9827039e069c0d58eef1d8e4e6aa27d44f1dea3b1c26f8212a89f0c6c1ce56cdad9a541ac18d85513225fac4c7983105923a3c0d38907132e0e941d798272f3a532478981cf2c0a5dfac18c99730aa116c23a81a7032606ac0d681a113225fac4c798311f8e171ca27898d079253fc7f3924f213e263c1d583a3304641fc7f19791039e0254b4f821309a658a48cc8115027604e4c615831b0aa11d40d38193035606844c7983130aa116c23a81a7032606ac0d681a113225fac48383ab0746608ca2d81cf2d3e4e6ac18ce8f05ce0b84c18979530aa2644bf589070cae5c54c54873512e2263c74782c5057e5e740c981ab035a0684c5794ad039e519c8b180332b12455c09c903d20be3e8c9f7839b274661c47e697ef1e461c6491a8699254e3ccc24a849d2b763a2cad4925128ea5f4430788572f7d60c60e79139042a084c26998af131e617ca4b823b24ea455c742903ca6431cd43588712a13f427c1cb58c3b1863e42a2dc7352f22516c9905823854a608aa2dd0c10792516ac07c96b301d5e564c897951f8e171c4c683c9222660c4c6dc3af213e605abcac9072fd6264438e9855315e52b4bca88f31f9a1cf434391372e295c9618d9724b0ab263cc5798550076577ac2ad7eb30aa4ef4c6d5855933225948b28996b1b730bc4c898db30aa33244c985cd2fd6241ca569851180e265c65a8ba7205a4d3c99597c7163e5cccb2697c518024ccc7f0933717724c542e38b3530c62ff4bba8c3b2072538466b93391ef230dc81b8cbd23965f0c9a08cd30b9647ac329971511c21e6c6a3920b1b965e74854987311222fcc8e68d9724ee43ec81a87051efa4c24c1e97c923ba1e9468b930719c24d1498095c31a265034c1a56c1984a51f2a06cd2b281961564c898db0b8e26341e48fc7315e61541d7909f2d8161564c88cb5174e40b49a7932b2f8e2c7cb99964d2f8a30049998c2f1fc24cdc5dc931531b6171c59a986317fa5dd461d903929c2483c99d8fc7131a0f248898d0721aa5fac48390fb30aa301c7bc8c37206e)))) (q (q (ReplayFast.packedGroup 6 0x264c3c993bd290a40cc77397e0a0573b9ca2c902aafd7130c04381fca5d3263c815803b120e4ba41d697eaa5d3263c81583ad00764ef477382b32d1a4ba444197e0afd759ac159502ba77a40acbf595f513225ff4afa8873120e26449de899311d223bc479898f2cd6115c23697eb129254f426e8ee730be073cae795770952102c24c950f131a3b1cc6597cf075e48b2abbd3bd132611c40e795f510e6241c4c888e911de23cc4c7966b30b25fac4a484dd1dce55dcb178f730b8e1cec8ee84710e76171c0e7894910e654f426e957728a611b422b985f2b9e241ca87938f23ee3f3432c90250d9624b438c97a32a765f448f351dda3ee3f3449687192fa2479ca3f875f2cba3c7c791919323b93dce4c993bd2fd657d44c8894910e654f42368457120e263cb35985f2b9e073c26e898d2a1e052477393bd1326073cbf595f5129221cc4c8953d09ba263c4c6945330be11b422b92351ee65a7cbd7502ba066241c81557fd92925ff448398590f3a2594b2e55cf843e0864ae757fd8f365ff2afad3bd081a4ef477397e09d8f171c82e4ec9931a15ac3a190989dcf10cc77351cb92e21ddcb5955d1a8b65742a6ccbf317f64c3ca6c559b9a5634fab84cbcb03862f32a31cdc128c53b9e4cb8ee72e1155c626e81cf2ae207b4a87567d97e64c0c87d97629dcf241c4359220af4b26347e3905ca25b1ac489653d392de4f4a815c84f0eca23d491088e511061e64c3485952055578e2619570a05755c4b0884c322815c26b848991277a40ac4c7838d1d1e1c747e38907255e3f340e886bd0d721aec3588fd72bc6452cbd255e389ba283c27b8eef1326578c1709895131a0304061938f246a4e140a492cb04163b9c0479497044645da815c98f120e4ef4b84838d1d1e40ac164967d039e13744c88fc72fd6566c4c78907277a5e94b84838d1d1e40ac1648cc90f361e74b3e81cf09ba301c6a38a0f09ee30bc4c897eb1b963bbc06080c32d324e148e58edd13c63b24763950ea397472cb35909b2dbe3f5cafa51cb932e030c06093852c2202e426e95710986341cb178cb521f62e9c816934f17e62ffc6098c272bee538499493332052335c99c90d51b2e2c7cb999317039e3f1c9058bb9262a5f147a9969d197a472c66997c7268a570cc318b352d7a1cec42e856b01e245a48d6860eab37263439d885d23ee4274bf2809d13c606ac105530bad3e3b1e17e8ec6b0c72c7cb998ba7262a2fcc65a9863206a5d8c98398972616566a815d67d21f6073c9de84dd180e263c4839709071a3a3c76e8a0f09ee2fcc4c88fc72fd6372c7778ba7132611c4af1902b05ce2ee498b93151d8e5f145fd938f131a1cec7e6960723fe125cb3581fd03fe0acc73d81392dd54e3e91a81492a1d59f65078907277a5e944c897092fd66094b3e879d0f36452cc0a8f9d131a48d41fa938eacfb263c4c897091f8e458cbf59825120e4ef4bd2838d1d1e3b7450784f7132e3bbc4c984712bc60b9c17081cf2cfa44b47e687190e4a3b1cc6386e70dc61a3c34a8f231e5645c4c3892e92d221d7c47782b3006661e417082e7318e0fdc7b596111f6e4aa4419905b27465a82c3cd2351f22263473d97d103fa479c8be947ead433d6495c51ff999632d46178ba7205a4d3c9948bf317fe4ccc8148993241e4cf460a91ff2bee538466b8ced2f8637e46cb82e105ce351c1c68a0f09ee263c4cb920b181e3094b4e8cbd19a64844a2d93452b865a84a54987913260b845f983f70272626490590772b3645f4261985b2c5e42f2c3cd3db246a2c7c5999879206a5d8cc10985b1a7e344cb1e95ed1a0e5534261949f2b6a34ec9828bcb179a53d40df80852e995a864c98d4709ee2fcc617898f131a2cd491a80b907ee04e4c3190352ec6616cc4c959a9ed704e47b58201097e5c6ac4cc48f099e07fcb8dd71b0456525abacce5b23a3023c89d570993225fac9de898f2e1247442cf8907132e255cbac81cf0e3a1374bd2879d0f365c74c4c987f131a18ecb5096c8aeb3265c4ab81cf0b3e1c7426e8a0f09ee241c777899313fe11c422b975931b66254bd2898d2d323b2c889969f228a4504a8788351ec61964200928922ee606404795b325f652cc2e58f20ad43414cb5051d1ae12263cbf593bd132247440e7899709ba283c27b89071dde5e943ce8ecb1d925b34483898f277a2644bd297eb2e124744add8cc9132e283c9058dcb177251d4b5e873b0ad6171c8fb868f2fca3d54953914b31b6444c1cd8595075a3c9c9455475974e40b45e0898f039e365c6fc8cb5185e43ec603934f17e62ffc6098c272bee538499493312052335c99c8d4709ba283c4c68b352d32408498a97c51ea65a7465e91cb19a65f0c95391130736341c1d697c7163e618c9a290352b865d8c98398971a2234ac985963cabeb3a3c1598fdd1dba00cc763950f208a10540a480972be93b264f181ab08b23b22765c3a307363b2c747528ba0b64512985d30130064c2a953c1cf09ba283c27b8eef070e0ef47478edd2d3e543c20a840b02924a9cab884bf22ba268c4e480e701e6025411d92751f2200cc9458175056556ee0e784dd141e13dc4838eef08e2115cbac82d307360e8cbd2969f0f6e1eccadd86590d1e1cec22b969f08e2073c26e898d2a1e19643478fd71ff556eea87820f013a42728e8ccb5185e) (q (ReplayFast.packedGroup 6 0x1c7c4cc8469079255a47bc982d01363f1c88d9901131a013c126809b24a247cca5f97c90a9a4f1496895ab2b7640f4c835901aee65a0ca065753932e1d8cba957c983a254da962d09b24a54d9e27f9366b1af0264c6b58f385c263cac7ac99711ee21acc7a5367a6ce4b144c697c909be5a0cb0b57c9af921c7cace52c5932e4b1444199012f921c7c9e483c106364404b5d88f7215d642686a9342a58b6404be48997039e4b1447b871f27920f0418d910110d642babe4cfc709fe43329b3c4ff26cd5c460e793d6a6cf4d9c4c6971107f20fec8f45711932e5c449b3871f2f9264244c6804f06365a6cc158469131a63ac4b898ef2fc221acb1b582bac0a60acc1658ef8d8e541ab88d71131dd4d9e4cb99010e3e11a42e393c9039e0f0418d910126ce220c1f788f7132e63d4a4e90af22fa45ec27491c8a6cf64041e0831b22021c7c2e393c9132e23dca4e93cea203171c38f910107395e5647d959eb057051491a57118e3e11a47e385c70b962634bd383c92e220c9c192839711ee60ac1fd91492f2a4d9c2ab95b923da49b2c15c5c7131a17342e5843d22e20ab4b68982b1f21642e20d8daab213074495758ef88d23f1c2e3898d009e0f24bd390c7072e5c4419382a5054e63bc21e590785020b7ac82d13931a9640e8a493ceb20313fca2c58ff839e134c10f8210b1930b8417398c8b1fb0a0c17082deb1f744e4178969eb1f305949c081aeb1ef4f6c1ca58f5932e18f4466919aae37093cbbb58c9b1925c6ac79c28124cd407e437901eb1e3194c34c58efa6ce4522c76c6592d6563ae7f187772cc163a688090c1073942be4cb93a324e25f6c85758e78282086c10658e58782013c04d824d246a041ac71c9990d7a253c7be4ec1a47a3d147f55655a27259547ca57c9878244248f9898d009e60b4126809b24a21c7c7e397c91332446c2348ec1132e3de495781d1278a56ec968854d213652fc7cf97732d0648d2addc98d2b5656eabdbc9052f6d638638f94dd255d43167eb90c4b1bf011c87f5443932e23dc439913ea63748d41cd521fa7b60e6aab4c9990fca55a2af0d5e11331431638f85c72591579eaf38f94a857088ca4b58859f2a40f402382dea6c31af4a83537ba0964deac1ac16d3069632611a82311f295f2618d97c8b1ab050410b58d9849a635a9dac1d327695f2627f97c8a3e72634027824d23e5586e0879290af935f241fd8eb52c365e0c4c64ea38f761ee494553ab8aa64b4479992beab4b4f0489b859b2b495f26b0d898d009e11a4bd083c905520a8c1c982df087a030c0608eb33069586e18d89972c36171c38f93c9200213fcbe488830782137c1ce93cb28a2547c9d593a2a3934e8c1ab98a323920ba493357c989fe5f2426f90baac3713fca2c535d878e0e5ab2ac0832ca951067619138ab2f135c4d15205aec6616ab51c1cf09be41da7f5c8c711923faabbbc4d72eed5886891804f24895aee26f93cab1af13740a5820a9de75c749574fbd97f655eeabd969ca00b111c7e958bda62e48bcc3258dda0ce5442760cebb1d820b7a86ec98d021243728f9c98d079e55029afd18923ab011ca89c2e72ad5585e4c6804f09be60b404d940dac1e48d2be4d7c90e3e13fc800940d1d6a12a41fd89972f4e54acbc1898d27924e8cb44945107820e72bc1c3c92f05503618d84ff281a11a41e497a1009e0e4c06180c105460b7c1548eb3306a10f2a06c98d2f9213fcbd3871f2792265c47b940cb06b05ac7c8540d878252741ce94512d115f2627f9458b07b0c7ca265577aaee36aa984c88528453df692a8a5d24a540de9578a3124b53de64cc886d246d59366129038a65704ec7ca57bfa0425ccc5998b1f01720f141d6839aaba3265c6cb91332ba153ee25f94faa517230c51b88bea54f3ed4967547590d65f9aabed57d1f2956ee08c8f94a31f171c8c75819ae666062a2fc98d0e6e517ab66c9990d8e259c7b65729949e5ca2790cced2f8552ceb46913ea77b5fc49de52fba3fa32d2ad9c1b12b11606698b9864a513263c11f95249d970eb4bd056c9a9ba463a9fec88327f95d36787912ea60b0eb4b0155af9b2e5f1c69493472b8656bac36c9931996483cc3651a5ae464692a4fd04120655d3eba78f90b0430f1405c839aa0775374b815837997a60da850d0a1207543ce04890f2a17b4ba44cb5879863661e2c5ccdf9317143ae4c9885d21d562664c9877710ba52dac47c4470076623a974d7f125d15a862b496809ed73f8c3bb9686b0f30f14a9756239e46588abf7cf112fdd3cae69d900ca903520480656eb8e3217dac58c73b316147feb058cd6a35b00d496758639a7a4032bd7c7350ac63f0abd1c96509c240aa88fcb4b223e2d22bffc1672ffd4096261830b214554be26f952ea58b45f44a492c4ad17137c0ec968ab1173b54c4554539f2615a439a8fc2a3bb53c47ca501f8ebe5442abac9672fce1cdcaba945eaf572594bd55031a062407a8e5c65723955e5691a978f2f295f9ebf398729ee7093404d83c5235548b60199148aff332d4908989719be3384bfc9306a14f0c2c85357cf8b2a4502794cf291f2d632e35286a713493b1e4c68f29310555de209840d25854dd643a9374ab9f408498a57fd99da5f1aafac30f20670e94bd05485a0be4182815c30f214d4fbe8a587b727dd4ba648392e92056) (ReplayFast.packedGroup 6 0x13e427e998714a6652c6e58991086610bc21b84f909fa26541d2838f1f8e0304753930b32923b8c7ce911b246a263c13893932aca00e4b0c8ebf2271652610d821d132643fcca49123008a3e7489c8f932d0253ba753c38f10e6372c4c88433085e10dc27c84fd1d4e3f1c1c78dcb132210ec219842f086e13e427e83a5010a271c0ff90792f523aac0ff8873074a196474b8ea11ffa48d4cc282712cae43447ee4eab9d563f5c07696df0d9643447bf97f69d57264404289c703fe5ea483c8fc7074a085407590d11efe5fdc7ce911b246a3aac8b04ea7a2a607f410099650d96426c753914b1f8e0e94868962d0ad24f544c79761027253941594ea793263a9c4c980c11b96196474b9235329a660c7f189072d653a9e753824901da4472753c993042a0384075808f21fe525c753903cb297561c86083c91326453cca58995074a4c2c9268995074a3e74bcf871f11ee18e49719761332a49b2971d0d12ab55e7e4ca898f332a5e7caad524da9ba3b8aca5d79f121e6644ca5887313223e74365924d2b0a65940ff965720f204ecbaf92770cfe4b8aca5cf9329ba452c7cc85692c5a5b6480b92b5131e5eec7f18139329566564ca803300723e4489c827127263afcb0c4ee39f26452cbcf82b52ec215a480b4eafaec20ad2bcfc873120a601a88ed49721fd3a9e7539274a9cb09c491a516184e24582bfbc90f1f2658b42b497791d564644cc94f7f9f8e0e9482c8f932c5a15a44c78eab32d6664abd4c0c12f523dfc4c98fc713223f5c07692c92fee43fa7bfc09b04295ea64c98e971d4240f4ca45503ac0e21cc3f887ef1b960c7c3f28995074a5e844c8842f086e661c52995030fde0c7c3f28995074a294c89197a92b0e409c07580ed2136411410a96810cb266444838ffd1172264cca380451efd540ea8196071b96264421d8433085e10dc27c84fd132a0e94813838f1f8e1b2c84d94e521a258b48a585693322664c4c78fb505664b3c138911d2f3d53966e5899324ca43fc7f1903d29ca6554b399234a9cb581c4398995074a54c448388cf2d661964a729299250e48d47578271292e3b8cb0c5503878a561a926cfdd249a540abd4c3c901ee03cc4c990452f5208528e4c23b2392131ca4b4ee18d96452c487962d202e263cbb0823b23924b3c2638ee1292e268c17f9778b3270ad487f976122964f52cc8c99504e653bc762cec52c31663eb9a998da61653bac00cdab22666002cc5c27125795986b308992b3134004a8f54e7931e1c9ca73502fa05e2642b30c4692cc153fe4c683c9009e53fa959c4f92565661e4c886c7312166161379668aa03265426383852a015a063cc9680b30709c4af757b193262414bd85981888e556a8c7d18f132165fe125811124e965f64c8871d2e3a40da98dc3c9263565ee7e68a391f916496c9288e4b2f33f1c1cd5977810a0dbc94a597587525cf2cb9c1d10d7a4552cb8c8f70076263a8ddc98f0e3e46eacb7c98d079e4942cb6cfe30f624992cb5d03d319265a604293feb2cf34ac9a495c326a24d6485095fb263a370c6d9954d2bda438469f5965a2fa130c93059639ca2392c82384df06b54b068be894b2581658647a88e2b2bf26442e397029f832ee44c78ba5245e3f02872c881120e4392caec83710762692cadcfe30eee0d7acaccebd29dd655e4c6810f077e48aacaac99308be0a249325953a2723e548928ea12a1d654648a96b2a0b31b2c82c500b84da59a29b6d36d20154bfe97f969cb29f34f4ada594d93264994025994ba7263e42ca4d01521fe01140258f9504f63e42ca3c77521363e647c88271280d635610d98d4b28b1ddc4c959439cda399492859419ca63a2489d511d9cee4472985c21b043a4c2c17c83011f2964fe09d821b03fe581cac6593d93265a647ca903d05064052c8fc085323e4ffa79cc4471ca6395479c593b85d65a7ac9cc41d2a1d46b68d68f94ac6708fcb1959378296093410b5935a73e3e52746ce8d323d63e60a098f8b267050483650f3931a042487959319d4a0842c97c6bd1f264de431d9412b25b1cbc39e91e6b257194ca095929847e44e4b2a813b22495a6eb4d8998b24f137ca79592594b6238a94bce931d0a0d82aa2c9952a8a4a5ac8fc9951d2a5514c8f542797f6533c60a9426b247196432b820ab2433964729809120da0d828e5c9152395647e74a8e8d252d6476b0381d1255d5f667ca91392fb153668a591bca41b0f04b67c28f2d9d4bfeb999325178261945fe92ff241a53628e2c28d2389646e18f80b9075a4c0ac8ccdc329174c74a45591791ee238ac8ac98f036a00d4c3d4feb931a4e8c7f5855f2479644e42e85a7105541d64c6809520e949ee93d898eb2235b447c8590f8ba23f22924c5a324914a161799284a9eb53d4917898eb21b3e448b38149042547b60a09214a9f3266436394f8ab7313a404d9172a393074435e93fea93b0d8486092b4a8fb264c3bb885d25694c0e1e2839aa61b2fcc60390fb261960ee5f98c0721f660eaa6cd733264a2f04c32931521fa53645f9930321f651f2b1bce531caa395c8bb58ef9f8e4b22c15d3c3088e10f2b4dc4dd20ed44064cc894922015aee3d888c2a6bf4f14c79935ea2034de49295907a8a25e82a23c2f5288d56aec2d8f66af933f8c3dc9264b203417cbc15367932e4d9c884898d009e))) (q (ReplayFast.packedGroup 6 0x5602ce2c55d0d3e415ace1c1cf2249670643e890711d141860e886bd20c166ee43999baad5f243cb5759bf878a6222a3cc44728f166f64cc87e9220166ee4a5911cb373026cb9a59b7888e00ec90459b5a2fa125c93059b3969656ec5a45449863e0c1ca248994a5830c3c27f92c0a753265c32088f727515256a4a8f94b3632414bd559afa6ce40144c759ad9efe52e2cc3d9871f2d66ae74293d6b35321f448288e0b34f26541839976a3af475c1054eafa56a1f2480b82e91d5d669643e890511c1668e6889966b34356d4ccfd0e11a75519e0499466a6eb1e6c9ba599d851e0f3c1b3567ba52e3e527a5d2d11e9659eac62c1cf318965fe116997ea7431af438e93a0ae3f139cb8f50718ad62454838599bac0e4b2285bc911216d66664cc83ef09fe5f82b3fcf0d1e1241e4b3f8996a5c713f497150b790c242daccbcfe30eee5d2abb8cfc70b8e5dc41cd526daec217eaccac5c72ee265e2971c3c323c5565e2689596af3f137c8c35731933242448ba581fae66607aa4dd49b2e62263a926cff31f614b0e952900105654bfe4ca8f0f1e2a416c3f292a8a08b3e4c2b193d4a2e345c48224fcb9f962f2c9a7902d174e2e944f58bcca6bf4d7c4c9575f8e3a5d7ac60d2213181633e19898ceaf9b0734be6592b9e0a64aaaddc6192b754eae9d5898eaae355c44cc5851b0a22642b1fc6c72c7d6446c1a9910a037406c97f5891b1222642bdbc87d2f6d6386c708990ad935b244c858dd9e1663729f7c7b527dd5fa678397e8a98b1af4a6257b19e065ec2cbbd977132956e64b295b8b283396cca05303863e4c0ac79d8f313255a8eb518998a9f753ec4cc53fd87de4ff28ead1d513254fc63f393f0a05740ac4cc50a7a14e266294dd29b1325603e489980ea25b44b44c855439e2e550aaf1d5e3133159ae223966aaa431f94a9050c993324324961511d933249845299252b2f765ec4c85983927e2662be4d0c12f915676ace8990af2b1ca4bca5037a06e2642984c7e926114b960e692e4b04b1f9cc124fdb9fb634c2c5ed8bd313565360429544abfb57f44cc516189fe57d2882cf071e1a26644b29104afef395c72994f49eff397472c94f4b30b139c1ae4ea1a2ce5cd29bfc03b26fd3aae4ca827306d65862bd4cf87132d5bae30a96ea9d7f263412696529dc72414c035949a2fa252c883950caf675ecc10b4ea789ca1354b2f5673a0da5d2acaac87332c139fe9338e6b24c9594e4c6809b2ca539ee73d8e7f27fd42369d18f970ede54c2924c59124914746b4c963723a245da9c1d383131d451e8008271228e2652934c8fb128e49a2cc5d98b13295bc674f96f09dc30744274892d2585442e7d2910ab11b62344c956e1928e5b828e4c63d1e396236aa5828f24cd4b1e4a889551349490e7d292429f83241c474581fb03e3f02ca3d03d331d4b169628998b31f264c83f89c124cd44fe47b90ae9efb3df44cc52698e5249a2c67d001065e633c89f4f1b84da5b6aa48d49113215a0632586352825664e4c8873b21365612a81c9910d7a5c0a81dc9910d7a40ea822c9070ca664ac44a88c0b02737046fb9812a5bb1cf496e5801932e365cc00591d9e2e490a744c21b03624a1a8bcd0012e253f6e69994391fb55e1627e83c70739540632c956cb30f18f4a5058019b3e6002ca5d94b131a661c4c8873b0d965612cc3c7ef0fe2265cca58dcb330e3e4c43988f50f32241c4765987b30e111c4c791091319661e3f7994b131a397ccc356a79e2e3c4c48396a6a48726348b48f970b4e490acc3d987329626343f787f11f261f944ca89910ba61ceca6a92c903a2581c8ad871f131d661e3f2831f132a0e946e599910fde1fc47c98f99132e652c4c6998714a6540413891672f0a45e41389001131a372c1d2917d1d123ce4884898e9d133e648b3898d0ac621cc6e589910ba61cec96496072eaa41e489f88db202e17849f651799322174c39d92c92c0e595c79c9109131d5e163f787f11f26652c4c6899310ba1e74bc2881722f22642a80c995074a66447c9898d1fba0aec15996191f2a3b54bb0950125263a24c8e82e5099245f489c898d1f26158c4398dcb1322174c39d996527aa4b240e888db11ba581cbaa907927525fb48c9979d272e4112c8ec9930f3a46f44c85179931a158c2e99178b26b05944c7575f8e3e5d7cc9a594b9b960c7c3f28995074a5e844c884ff14a6265c439994b0d7a252c930594b9b960c7c3f28995074a5e8421b994b0fca2654c8e81e3010a02040f781dd2a0564761e288732c0e1fc43f78dcb063e1f944ca83a52f42264421d8433085e13e427e998714a6561ccbc902701860304964991d124a426c7eb873b3326426c36599791b9610cc2178437132a448c07180eb2d023c6c02181a5331e085278dd9911e36448c9858e6b208a0854ba28659120e3ff434988b91326651c17182e5027e3a5c7ca81fb1f464b1cc4692410476263a78dc2b52ec2650c9ea91392e6a452c46e90450cb2613480a5993b3261a0c2b48f1b132643fc95f98c92391664e84d86cb2c0e372cb40999326163b844c992651fc647244c795610a9a23dc46e92bf211a19fc83c96b332aa59cc7c8594bb296072c75387e5063e26541d2827127260d3cb0c4ea7a46a0f14ac3594b90e61fc43f78dcb063e1f944ca83a52f42264421d842f086e) (q (ReplayFast.packedGroup 6 0x62fc2d588271eaa467ca105a79b4f22662d3ec9910e321c9438e9627078a21744cc84df0136073cb0390a721b613ec27b888334fa6994c6c960527ae196411089052fa23ff4c5f971512ba073c8ad84df26165d0cc6399d3331a0a043c993f8b31b0e941398e8eb4cb26640e784df21b6220c85384f709f6026caf4873b34ca15ac48791b92d565a34cc65a7d932226640e784df21b6220cb1390a709ee13ec18d9a7d078a217426f809b039e0934cef98d92c0a4f5c32c89052fa23ff4b8a895d101e20a4d3f871d0442073cb03831b09be1c9438c968d1f0651944d28fab2d3e53bca2885e9255a5d0cd0f54efa5420c0c3e683a529dd69fe4758793074a4c2cc448e8f04e248d2d3ed5e9074a3aaacc6c3a533195d0e7d09742ac4f264438f8999039e69e4b135a7b89be026c8f4839301e25bc2d3cc4ff20a20fe4b72c3fb23d1589e4cc831b09be026c1e29173039e433caf496051ee6065cb1391b8abd324144cc84df039e0c6c1e2809b0e7615acaf49a372d5663041c9839b3246086410f913909f603a4b729628b4ef335ca475a47839252c2c8cd54d3231630689180f932461a3aad4c4df0136264c0e798f32b52448c02298c0ab53137c04d8993039e55ac7f6903d26160b8c17293af2b52084432c9879132e0924d2358c1a2725aaad23da472e295efe22d9a56a2a313748a85a6f93320eb405c986aa5ef4bdc93e5a75932a69d485e51e384a2478ace1c13b338567e61d999f8b2774e6c89c82ed327562f6c5e8ba70e3e26427f6c99307823fb2c5ed8bd34de266418d9733163e408459983c5075a02e41cd5a6fb4de62f418f97beb4df62f4d3798c1131e40845999733163e02e42f885eb078a421cce48996b4b315acd2c59c9932a534c4a499c8b4eb40048a05a73a5225a7ac60c71f132169bec5e9733163e17bc8108b3313221cecac286cd0d9669bc4c9899707921c7c4c780b90be217ac4399087132a25248a09001120e6302d38c3ad2e7d69bea6c888923d53af643991b8b41b264c1e49a0ca28f451c4cb56ad82125ab2ce4d9c9228159864c996610792013c75e90c6b4db00ec22383ad241169ae4c9828724c95556aaa80deb4d32ee49179a4eb4cf509cafb5a658f26243cd328999039e41444418ee3132d6996c2c8996b1db264c1e0935eb22720ccc89517ba2f6285483b5811a0da604427498ecb4c7394c72d9656b29b41b4ca68f94b03f607c81a577788ea5ddad30c0931d0e0842c76d1872e9627347f1828131da5cd275cc2871d725d2ad2fc7190e4a2692a0bc90711d93f6e3d999a8a22f430c88b50499ca2392c4cc83f52091442e8858fdaa57f263c2a692beb2bb657469853b587ee4ed299dc3a931ed4ce699c933b2e5a335aa76d4ed1319697627f9a5ca08f3e448239416ac872454b215a5da1820c6c8fc5963879e026c1439962b4b75ccc98a5a5990ba183ad2bc4f709f6268a9a0d7872681695618d9686b4a706e434c56b9ad725a72d28cfe325153aee75d8ec306c95856ad098812c2a4732d27cbc130c95a067828f091e1a1b2cb40505189fe4142d26c07f251945e6b469178b463264c72d8e5d346153beaad94ef0072631ab55d3d72d5557a6af49a4b81e2648ad24c31b1ed55c6e27d971ab48f268c467907ab48b0d941af90c1277d3d5e7ab8f5d21d1690e43e9222a4b349644cb54eb849253aad20c823104a4a72d1fd7ff1f2168f67e3999ab477266427f938b20a139866098c269d03264c14784db1d02398274ac8f533f53a1e7438e9506c139869c28e6124c968e64358907118168de48795e8b46b45248125673860e59cad19c3c131e568c61e09946b45f5be49085a2d97e643ec7f45a2b8d8e4982d14d17d220e4af2b73c9072dcd689e9d1928ab44b5804a665a2391ee23a2760cec11319688647b88e8b43f3aacab154d7aabe535a865d0cb13316876466864d2169686e483846911d168661439392b42f13a426f9260b42b08749cd5a13a0a22662d08d22f131d547ea9f951f24d65a349c15a0fa2b6111c79c912b1f2968364c982892d2d567e392959eb41721b4c3b5a098c9e233443588bcb40f1934c5850c9933213748645485a90a26629d9c145276568062329a00b40b264c81e847131be5252d01d68d11ee455ac5fc59b317d680626c91e2b3ff11d48f159fdad1a23dc9cf59d985c2676290cd4cd243167eeb469971056567e64ca80870986662acd1c9951a12668acaad72332a93ee64c98ccb1f724cf2c13c99319963ee4c1359f7902e54c2925c98d0c2e215c92559f58c8219f2cf9c73b2fdd4fb69f6898cb3e309cc74757d192d61d0448197d0b37766ec4cc5073843641cacaed95d1a6567be483979cb3db452ccd44edf87823b7aca3d947132555164ca906d2a8967ae48388e0ab0749b4ac158bf8c2220ccc5f59e987820e72cf3c99910fa57f2cf2c3ef28f13ca6b5e8f28b3c73e4ca4396a0b3c3111c804510da21a264279acf45247a3cd47cb59df828a5812ceed3a310da4ae2cedc98f088e06c496759199b664d4cc8c59d984e60ae2cebc4e729ad6756860839ab3a70c2c8368366b3a31cec7eb8ffab39f264438e971d255d56c639a95b0a6ff4dfc4c759cd9cb639744c9903d0506117c80a50cb89b6432ace5c41d1b556726800977cb38f02fc9ed9167028a4e6aac0c99710d6) (ReplayFast.packedGroup 6 0x496e92d984909fe64c43f2898d078a24cc97698910182030c0e7984d09be026ca6b5667acbe4a02c24c991309264c43f2925b131a0f14495892f12661fac18f84df23d63e74b339a55051a0a147f39235094e5614c48950934c2050cb298f94accf439404d9666b093073c3f2925b131a0c7cc24984db262496c4c6892b125e1f9418f89070136137cb43992330996126b828992a52f2634048929724a164c64998fd7132269ec7e4525b932224cc39d9584a0e31cec8385515b0124daac06cf9d297d453e188914ea0eb26341e490749ecb0c1cbc450ef8ca6542aa88c79b2a21561e39a902eadaf194c873550d810e130ca8659499122515a883d10732925b5c7c859ff84a60f5ccff550d83a6543283ac98d009e41d2d3dda7b0b8e2632833c0872a193d3618d84ff289969eed3d8f4ca4075684c4092032399399e2019286ac773d84b1d5453922a514a7a6cf4d09fe3f1cbc04f4d9e9a264c482887d09be399ccf588e91e4a1e6c84d9a490b965374c958653118a22444cb4f4d8b8e3d347e3982d079e026c26f8e670b961734833831b332a5e9ca2884ff094e67ac48399bf2b0e26548778949132d43be4ca89410e0a426c7b190ef106a50dc1b394351eca0a0482d86591f4260327a6cfc7079e026c26f8e671e9a3f1c27f90cc9e9b21f448399eb039e66fcc35831b34aa51448b997051fc622e487286590c9a537479f820f2a123d8cac289272e8a44e47a69514b05b2634027982c9ccf399c2e3898d12ce13a4517892d01360c6c7b884a724b63f5cc9895089ccf25942e3898d12ce13a404d83c5063645cc517892d1f8e5e24253925b1fae399cd308f94a6db4db4c245691a3e6264ac60c4ff31c556a64ca83071d555efe4ca89490ebe3d32c7fc88310fa684acefd0010eca5df2c9fc3c1210d6376786909131b94d7627e935ca3bb263c139844723b943268648998b33f34244ca8f61333d3d764c685630e764fb2ac8c9991322171ca51515fa2be0ad2c36d86d2b224842a33c21d06de519a7accf591eba466a76ec99305da499aba7cff32e9d57164c68091252e5712ca8c65732a168ee7288e491c9a26648a49a3ab2cf130c983c4ff07de12eac4bd211312e5cb498359a3849e5ddacfcd9f9132960ee4ca99f930b95b5eb6b998aa1bf030c4c65a7d88e23fb2a03d001280d69de0e88fd70dc246227dcc86b23653eb64638faca567132412083a72565423e27f843ca7c34f84847955aaaaf393c7269556b1570fecbf1548f847e45528a9c08722a55a764c886cb23ed56be0e88fc723ed67de40d99f6aba340f480a5a6396962d24ad086232df169ee36387352b09589e7e38fc8a4331c6490c9a5ea0733c8c82b522b931a0f149154f539a62210c699576ba0025daa78ec98f11ee3c72c5ed05b28fd43261f790c8b4df69bc58f973313221c7460398bd1ea64c949a78c01299e40e49949333266a351cb139a7b34c6341cc1390d5132a332c4cc84df039e37e4ae88cd72b5e5a64617969d132e365ca47886b2f8e69e4c5555afb4de2c7cb9989910e3a301cc5e8f53264a4d3c60094cf20724ca499993351a8e589cd3d9a631a0e2654ad78fb9199630bcb4e9a76ab5f26640e79a789f73609c86a89991f7236ac6e58d1d1bf25f1cad78c2f2d3956bead7899710d669f2ad7d5af1a6234cca8c884b1e22437c6cb96c6aba3582c617969cb04f332c4c9920f267969deb059a769f73264c18d9704b4c7264c4cc8d1d09be073c6fc96070616130c8ad9a632e42436cb828fb9110636ac6178dcb22b65a74b059a7d304e5f0cae85a7b93320c6cd3789911a8e589c665899309be026c58f9733264a4d3c99498bd18024ccca678c070e3a3d4c81c9335039e28bc38f8df92c0e69e46e59a7b09f613dc617969d2c164ce466b948f2f8660ec4cc84f709f6073cd3c831b11061254cd1996734fa3b74a2d8999092a220c27b84fb039e69e46e58993079e137c04d8df9327e0c6c4c983cf09be026c0e7824d278a677cad693d7009e6394c7f931b04323b4cbdf9224b27f1cec9118907327e56a4c60980b081a5a446d598fb318e341c6cb96c6b2cf265468497c71332073c8ad888334f2372c4c983cf09be026c6fc9a7d1a223b746cb99671b560a3c2068e7f33a560ee86d92cb29f62654683917d24165f1c4cb8d97268a570cc1d886b132d60eec1d884f319a1d94c55989d232e43bc8fb94d10fc643b2d3dc9990636264c1e784df0136073c39287192056684c4ca8883132e69ec1c997a120923adc07880ef28a20d9c108820b328241fcbe888350436196448394472e2a629cc1858ab9b9636acd3e98aab077365c4cb8ba71bf23fc46888d2b2c7a616cc1d873b2bd226644c983cf09be026c0e793e317724c5487e9709120e525cc609080abd336acc5558fba012341c6cb96c69dbb44cc4cb59a39106372c4c983cf1332137c04d8df907ea3adc6d589971b2e0d9c8999a7d28b6668c4c983cf1332137c04d81cf1bf25b1c683915b33a60dac19a8e7f008a4ffc83f8edd31f569f69118ff0ac4f26640e79a79132228bcb13899909be026c0e79a7d132a57a4d3e89951332264438c87252c4e026c0e798d92c0a196486789052fa23ff4b8a881d12ba203c8dc8f83134a21349db8996abd357a439d856b121e3e9cd1b96bd2d5645a41109a5923ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x482c68e8d24a9c7021ca7158fb9fae1cd410859aba0da0c1c1b34e919d2266aad23cbcb179a5c24d2394f4adc75684a7a57bf836a011c93f5447997a511a87ed12321f94e9e7848f05274e64aab4ad6951f2560b627f90cca4bf240c4b5925ea2d7696cc2b97631992264c7f79a632eb9471e04b91c6a96f32fc8ed589f925a40daccfd99f13260fbcc4f4ff1875a3fc2ccfd99f1326627e27f9025132a265c92d879b2575667e24c84ab094212a4ccf989f132626344cb877309fe52dc4c69109131e264439d9a7b0ad61dcc4cb8915343a13fc8b59a0b125a60b28b5cf631ed226348b4916b21ea430404e839d22e651441d297bf2dc626547cb89491f4244e4c7d9140a96f52dc860839d074a265492d92bab1f73edc9ff589f9e16667c4c68f0d313d667e1fd8f9f094a3f9aca8c96732a158eeb1d999e9fe313fcc7b5955a06a615cad096f6aeaf264c48a9756b1fb11c402783c931f959a67c890412cd14dde3ae93769edf3dbcb9a4f29931a15ac79494eca9a7213ca6950f1a1e226429cfc98f02ca111c9cf532d888e423ab67c4db2d9d5f2ebe5920f132552ae4cc87ef2955687e790972d2f8560b62e3873b1f915a167e386cd0d9667b44c996850b8e60b2b42d6851a8e1b2c36699ed1326483c6659a7b1bee265c8998dab1b2e687c6838995185e1b1c35e8bf3265a4cc487d8c071b962ee4caa8fcb196a398481495f7267a5cac86a97fd2d8e3fc4b7d8c0f17f663ec99c56858d8e5a142739a1f132a265c4a488730d9a1b2c0e885c729ba26343f4875f01365a641e2947f224247ac96d917702924eba9afc993078211c47f681a926bd69a6b999a69174d687e36686cb343e67b44c95a1f9f8e5082b7ec28f09ce0f3cb7e56858d9653743f7896534f65a1436586cd33da264c7e39420ad0b26548b28996b2d30874cb4533997724ce2be3d7fd2f8e5cb6b968cd2aa5b26341e4952c9ff726340258ffaab5b5b04a1f57cf932a1facbe752158b8e5a22914c73b24513a6689a8f909fbf3f7c9d852d99e123c2c36698e0ab7759acaad56d19fae3f32a52c09b27c627bca525835b06a2642be2d14b11c160d6c1a898f06360c1c4ca831f29120c7418c97871f225a0cbb98996b06b60d418d8307132a0934be281d1133252249e286cb0d9a0c6402783cf26ce67b4b68831b060e26541269489278a5a0c0a2835327360874ca356d19fe648d4c7296d11ff60f3cbb096b7301656ec2e392d925a160d618d8307132a0934be281d1133252249e286cb0d9a0c7418c804f079e60d4cf68e99278a67b490a835324ca41fc0ca8e75301666e290ad2152b5a06549124e99b1ca3a64b41939b06a60874ca357c5932e0c1c4ca831b063e57fab99d73330ca5f14b429a5aa55b615cb6054ef89d213744614fab89fe688ad3fda7b2e015fee7cb93a32ff54fe6bb194f530ad6636c5a90fb2df55d0e4c68b332e8557f684895fcae8752a498c5a658782395c1409672a8430f04c44519fb0ae520c81a5933b266475aa82c98d049a5412d19da3313254ede0da81b11dbd54764a4925b2a393e0e9c0837306f2597a7fec99512ae4aa2c6cd38b31b143f6027868ea1e31c7c878515183b245428e1d4dd0e3e470a98ad18f299d659e26e81cf32cd478e1e991e2abd3301c87d957b981e59328d4ccb52ffa5f1ca5c8cd31efe46a465e98292af5408681098652f8a5a14ae75339a32e2f04be29a69174e573ab94d729132960664c78ba5245e60629f4d317305248bc5d357298eca255cb9493e8b4cf4cb4d3358cda61e463c99994cf31994bf68cb92fcaf8f33bcbe3545b99de516abe1ccef2f854c06676945a9fcb3f94980560bac164ce2c53d60b19b15386a709338a88f538466c4fcb9f962ffa876cfcb18014ca67e59328a69f4d3c5ff518fa69e3002987d34f2651526ea4d930ea06b526c81a5317a9362ff2b99d733262d4c96b999324a043408498b58a19e0a3c34784890723415d3e91a974ea8973c4ca2598a0b29b65344ca5495a92a264ab72c4372dc9692626f9a48acff3c14b3f55b1ab622642822d663208964ae786992aa1df221c877551190fe5442c55c167315541468288998ae3711d4b8d59fb91ea67ead14c94934515f5e43e951cb44321ccd10544986365122cdecf0b33793b8e4358ee29e033bfc7808efb1df25f5abf4cf052fd153e6a7c8998a5df1f9c977514f8182453a87ad0f51319637678398dcaaaf0c74aab589b9fae027407a9246a2f745ec4cc568190f65a029d9c1cb2765666e7e3999aaf633c14bd8501f8fc6407ab50c7952d414fc635a93f09e533d1479459f5a48267d2c7dc5c71669699e9999a66b19b57dc7f05a67b4ce3f828d3c90f234d4dc69b88ba7205a4d3cc6698fb185e40a2c66d8cd185e40a2c7dd371174e40b49a798fb3136408459a874326524ccc5ff918f17e54dc69b8934f264a408459a89910b8e1cec38f8fcca663301c87d9330a6e34ca49b88bff266630bc8145197a0424c92c4ec87323dd4dc66179029319a26445f986b126e1398660390fb1cc16336603932921f64cc2ce9d34f31f74ca46009332a9f321f4a7c5a1986126862a6bd05501bd61364c88737231d4bb64c997b12296241488188e0b26b4d9cc9a5931856232d2aacd559037606f4a3d59d7affe675ac24c86d342d5bceca196f324f9) (ReplayFast.packedGroup 6 0x32d4899871d342e266418d8d97174e40b4987898f185e137c6648df91b9634744c68b35353648c4126809b078a5e1c8108b1f1b5645cc8c7933320525b1cd0b899909be0c6c4c683c5013645cc4c98f6b049a241438e86b120364294b64978b1f3e3afc749938b31aa3e52b63d3152bee66ccb0591ff1a8e32f4d0f96c719a664dc683945b323164de6648cd32422451cc62523182960c6c4c784df131a48c4126809b078a5e1c35891c5271664dc829907903ce6204bd958d9af0e6362a4ed49d13195b1e6cb8cc91a3a32f49d08cd31a525b1c9a392112b863d42d4dda1713320c6c94f898caa9f243cc2c58d7b1ae53227a8cd97132e451cd478f512a9d66ce5d39021013609344c7943b185e137cd4581cf2046082c8f681a533656a0669f9a80a38f03048e34febada63faa94fc3ad2e75632ec6596089fd32cd47f459ad9992264ccd691fd253d553ec27954ea74333244c991ff300159d6126967527415efe81e97bf1f2968c61409a30b5330c6c18f937cb42f1af438e9037255e26347e38ebf337e685c4ca547386360c7cc71595bb2b6264ad0bc6bd10fa253cd0b94730e3a2634126809b078a6a64c71831f22e6409cae28f950282475ad4cc98d078a026c126887d0d7a253cd0b9473063645ccc62549d817266facadd95b293961ae05c986aaf67459cbd958d98136139cc6c828d34a9421e1e090869fd3698c7f4587ba18248f2bbdd77b30f56a5e65f8cd330d96a5697d929eaf3f5e7ca588f82b52730741108c1ab523397472d96feb51f3c3c78897ca9e333c5c78c97caa28f394c72a96feb0035ff497d97c6b377266435e99bab07726540e9903f30754feeaf68df927f53fd6b7f8feea6af1e943d698589f5b23fc4778faca81f4f6ca0750d988c20fbc9965829b052303abd6c9052f5946c604e90f4b1731c5439686f11f514cb60b2932cb4fb69f44c9526393322594931500d844a49d2c56d8b5351150c6a18898ca85f625c68851b78d7a2662a18c24d28616a2e6039a8ab0534c5ca419828a7eb4fd48db563ba24658ec7e385c7131a0934a17563b8d121c747e6513f932e21ac89f58f9b1f23e52a61d8292bd13e2e7c594c2a0eb263491a90751f213e1e3c98f86a36f46dc7cb5485a422516aadacfc7255d444e1e49112a69355bc98d5907af4e641a7f2c97121861dd448388c2ab6347fca4558e1a55e63842e5887f2f895f1e65e97c6b20f641c2f957c5920a5f12d45d82935154946c1498b4aaf72fecabd4fdfa60a264a9bdd37526f551cea399488a86326341e2968b246a50c28edc165335151ce92d9472af8f629cbe34e65933252fcc7155adb0ae56b2734c4ff2f0140ce18390329ce748d4cdf554fa6a2553a80dc6eb0dd25acab88c09b09be5c42941c993051e0f3cb4b55d790e2575a737c87125c15c860e79720afa75f4c4cc4e93931a023cc3c8e93245558f6274913d23115d667299758b103620401c898ea6ef1e449bb5565888e0e94ab25881b10258f44878e6f3102243cb1e843b30b2265a737ce6f085e5a34472588193226204941963d203639cc7348e6523b6263c7378e531cae4a0c9c0890f2c7a39cc0e38e691cca26347ef85690d223f5c04d9250a3b73f1c4c68fc91fae026c9284fdf8d9a426c7ef8f9f02ce48d2c40d63d1332243cc4081cf3425406e4c7968d088e243c472588191066204737842d2d1a238ac40c88308722382b1ec98f250639943c9963d071a485c4cb842f2d1a21ac8dc563d9cca4a0c729898f1cae4e0448787930f3a1e6c6a3963d196a2ee45d3898d31022cd4bfb8c2f01722c7c80d8cbd1f8e532cb3e91db205a40848c795cf30525dd4afb98a71caa5bfc908945b261e4ccc99b94e1343e43ecad88c0717e63f946898d2b269239cc73b81c71cd256d47ce914b290a372cb1d968d315a46e2b1dcfc71322556c4ca8d071ec258ec6a0900d1f7e62e484d91b121b25612adacdab0f2632d45dc8ba7131a620459a97f7185e02e458f901b197a1e6c3ce8fc7299659f48ed902d2042463cae798292eea57dcc538e551ca65bfc908945b261e4ccc99b94e1343e43ecad88c0717e63f946898d2b2692030c6a3890f131e48d4a4f89951a0e3d84b1d8d41201a56d47df901d1b664d5c7fa865322961654c00966b297e0ad415b9451228d60066fc98009feb26347fa8fd701364942736c883085a5a348dc50d9813a3f5cb795485931e111c0b38e6eac7b32d4729898f1cae4e045dc8ba7131a620459a97f7185e02e458f901b197a3f1ca65967d23b640b4810918f2b9e60a4bba95f7314e3954b7f921128b64c3c999933729c2687c87d89912b62301c5f98fe51a2634ac9a480c3018258f4b35909b2b0a3f5c04d96f2ac7b26646fc81cf270a365caf195c3132a341cb1e8dcb09fe5ffca425283931e4a0c93e89e9132e5a3443591b89ccb263c73290d9250649f44f489972d1a21ac8dc50d99cd239cc86c4e659cca39b486c59ada06a5d8c65a8fef335a5d727a4c73b29d9470e7828f0723855476436951d1ef13dde7bb8f491f2d6a368bf925b12813b4660390fb1da169fed3f8990a917483cbfe4fbda1f63ef2aa7d54f29156a2e6079a89a1f65beac8ccd2921c24d1469f95c32bda6462d43cbf333196a16b1d95b4aa8326341e29540b507660c4499530b50340349a69918a5b7)) (q (ReplayFast.packedGroup 6 0x26444ca89931eca0e9418397711d56561cd3184e7131a44244c784470e7615ac487843b346e5b748fb92c90cb20744b0393af22b63e5401c81c72501698e18383a52ee253a4cdf809b018648d48b397ff2abe263c38f96d0aff3332465a9a6917f6303cb7d8cbd19a6264c5dc92112ff2698c98c5aa78b4e1844d2c5aa5a9525d72d08ccc9196a32f466990fb180e264c5f99a972ff268447685aa3a1f6301c5f98b1f1da25d8ccaad41f206a655478b91ccafbb171c8fb4f65932226544c9830720660e947b2898d073a15ac39d90c121663d14487969d2fba47da78ecda12809439e4c7890f28064b643ce879b2296426c87386392b0a19fc78e516badee3b447f758039772600c7bf916ab00733244c98bb91fde600c8b55aa191ee23b2c56da89315a51dca4d5a9f91ee23a2d4accc913266a54bae575193265d444c65a9da2665532c23d5b7329e50e4c238f669ea31934a2b56ef9a4a5bba9a9d353132969a69929a68af6743b4a6759199b86367c6d79813aa9a604a9c5d94f1b3e36bc6e29323214257ec8ef98671b815d6e173975aaf173e64a5f56c99a4a4cca80dd5fb214141d64c9898d341a41d2bcfc1b5036206dc0d9979eb26f55346cf9231280a64dacd9d76d1b9666cab0fd5ed2b6e5db4b0f5463aeda370c98e93452b6e570c6cf901d1b5e518ad40c64111ee5fea7d4c7331f51520ea419732a197432cd409a4f9b964c72ae0c22728555cb66e191dea3fb477cd4056e3b0ae5b8c8cf561f9b3e370c6d7961f3503639cd405579a3fe32f47498cd32b8648449a893732af14c0698091fd2e59687e7909a1f23fb47f4ae05911864a64429e9c73927a554b64c680b92a594d4e87093452b364d349a95483a906693ab63d95b21416a06cad9030a85b4d1c69295c332fa50b28e7cd25351e476297ed02129064bf2a16d3512bda50b29fdd3432822570c9fd59b3a462370ccd99030addf5bbcaed5579a46257b4abc9030b26f370c85099b3a63a656aabcd57932b56366adb8dc325e7367caed58f79992264c99e92fb29c14d4e9a895ed26b25db48508dc3263a57ea869cd3b21a5407680e9352a80b40746da554daa9a4d4aaedd54d1b6965f66958d40a68f34a49a353339a523502987d30f26654ca69949332a6b337dc9ac53239bee4c8aafdcdf72bf548c66fc9358b1cf37e4991595b9bf257ea7f2c8751fc96a6ed4d898ca43321ac90c5107a2fa252488351719e1a3c248b85539aa72656ab4ad1032d2967d638d99f4abfb57f44cc52e389ca4b8ab24c7392c913d267a4898ca9c7538c4ca54d3a9a62652d32ce5d34c94b6696c8990adcb0fe4b72592b9e1264aad18da31132561961869392ae435c844cc51e389ca478aac3d5871321526e98b949aa567111495958ab83a662aacdecf0733795fa63ce97e8ab6356c49d05317ae664c5ab0bd617132d40360d9823d048e047c806525f90b61cf492f5617a05266ecb0b9855312a2632b0bd0292c2e66ecc328993120a639c918898ca6f713ec1ce5865932a40a4cdd830f30ca65d4c4a898cb0cb40a44c9986501722634bd8937b0f3665f29bdc9932c2e2414c2c5865932661943cd879d32fa2654cdf898cb0cb264cb0b890530b14bf697e9864a583241c4745089ac5e45a27a6d0d5268968bed178d10ac2f585c81484ff3375585eb0b99bb2051585eb0b83f907f64f6c8f05617a052585c7a699baac2f585c8b7898d2052264c3bb89052c76264c42e9088ac2f45bc4c690292c2e255ccd789932582677cb1d97b1120a4deca3e863b11b64962960d2c10d7a0744d0952c1931e1c6c8b790371319585e1d6916f131a40a44ca96172efa00ec802900104e26604b1d8993337621ac483877710ba0c3c96095db280a4a74c7b80bd017e47040ec92f2ac2f40a4cdd8995075a0c3c960898f11ee190492c900129c5685e87799e2b3e30e94cf858e7a6ea65f43ce9858b1732cd4d49916aa7eb4fd479b98b8ab8b698c81a4ebf9332453c26197d2b3ff13ec26c99fea8e71dcca6c586db53226527f4d2111fd261b2971c24f25c54cc69949330aceb646cc60550580865412b0dc3bf2c35529612694a4a05340a435e871d2cea265418383a5332a4abab3ad0290d7a1c7481b90290d7a1c744cb92af131a547404d9675078a51cc35e894f10da6a34adc84e91f8e3afcae298e71f2940a6814898d0b8e1c7439d8fccb1d32634c748f44a05340a44cc81cf34f14bce7c89149026a4bca814d029342e266489698952c2d50aea15903cac2f2634b459616a93b257ca6653739a3a4dca816c3ab09ee0e72743c0931d0e4f5a9b9d3732e5a34a2749cd1d268e4d0c69490e11a0e5f1ab96d3012e5a516ac65d1831ea6632aab0cb4b0c522d22c70c86b23dd40a6814899331c2171cab058e1932640a4d0b899931c20c6c26f898d049a026c1e291732ac23f1c75f8e931f2a050410d820caac31c6c7e692af0d121ae435d914b2f8a558488158e18e361ac483798e0b5375b4c7605029b12a40a4d4d899521c234244c989972b9232d48999a1713320c6c6cb8ba7205a263c61784df199237e46e58d1d131a2cd4a4e824d01360f14c6c9021163e45cccd98dab319a4c5465e95f719a664dca70972b27425f0c8e78d29268a6a02814c6b128a96a6ec4a9a9aa4630c6c94f5a9b932e255c2cf89932b92) (q (ReplayFast.packedGroup 6 0x594c27f930731864432983c3ef039e5ffc1e29a990136630c98398af26b607acb79913b201647a2c06d8590f3a6034b3d894910e66a3475e88ef11e61cbc845884d325a496c48798590f3a1e6c27497931052196493b935b2cb647aca0996812cfe2264767880720663edcbea567b839e69541e29a9901360a34b3d55e1ab0a074436686cb23d652d48a5898f174e696c61796fb3422687caf084e72d32555c3f29375213653742b490172c6a5de496491930bda4704cc08eceaaaf561436688730d9647aca5a898f09ce243cb35914b03a2555cd3b94dcaaaf4b24b03955734ee426aaf0c99321a232d465e95850d9a21cc36591eb296a263c487966b229623b40e88cc92e5636ac89995e110e6252448787e52f5667bcab49161111e62f2af0cd1d1d264dccaf084e92ee6137cd0594350fd252fc7cb912f1a8e53742b496351f4657b49648fbf2c0e4d44bab83a52066456caa8843b259d5d5e6a391331b56341c6888d252b6e4b4c6e19323214257ec8ef8dc11b5e365c6cf55e19326561436688730d96243c8a588ed1292578404d8993078a561436688730d9652d44c790d1121e59ac8a588ed03a20c7c3f48929297e45cc7b5836129ba682ca1a8569202e230cbab92c91f2e5aac2f685e7111e212c89c919d074a462aaf0d2bb2bc2426ca6e892d30f269242b490172592682ca1a88c30bda179c7cb888f2cc957864398993121e1b34365914b11da23bc95d95e1213653744b089590ad24b243479a5f11664ad47c09756aaaf026c1e2898f2ffe5a647cc856933ae3fcc34896ab0182555cbe681e9230169de3b99594aabf0744b4c8fd712920f1404d91c5063e0c1c18c8ff32abe3e64d3b909b22425fd28e2c09b078a4714b3d53999fae026cd249923117149de7e394dd337e5a04767567baabe46aac06da8d09d2494cc0696538e763f5c88e9253063e0f1404d9793238a45cc0a192352ca659ec91550b5afba265c4a4899110e66a34274872f0e7a264c4878dab2a0e25641e29a9901365e4c8b983611ed6196485a9a1d30e64e8c89791cd1f46166c42594f524ee26444c990d1121e5f74a839a9921ce59ac65a8bf3163e69a45fd9325269e509caf48cc92e564c3c99a98f721f6301c607873b166a607cb609a1f1d2632f45dc931901360f1468e894910e66a3489984e91fae30bc9cc97f91da22e9c9b998031a2652046928fbf26a23d5427f81cf315e69ec8d5935b2ca66204b7a80c3027207ac21c91f0a4ef3af4c2c94cd111e22443ce884d24ee52fc4034f55a266351cadb92d31b864c8c85095fb23be37046d78d971b3d3d9632c8f6eaabf026caaf8f64b2ef4004a3f51859fae4612bb8d2bf1f2552d6439914b11ee58e2be7d7cf1f2552e62b59a91228e52e4b7f91392326024ca5a56a3a6163a3abeec9972fba26444c996a32b92243c4ca83a52b525dc44cc84c3061e65dca7a90e1163e4c945f9934f34d2509c9878cb5266e21ac8998dab1a8e372c6848cc917f62ee461795f731ee43547aa8fab2a9e2e9c3ce999534b66144768998d180e6a5c9d08d112b36365caf6942d28c634747b098b91fde1cecd5396f89eab266418793cca7fb4e849fd545d8e765172b51d771133226544c997dd121e264418784c3074a5a8c4ca97711d7e030ccdf56a3931a171c39d9a372b525a8c0e790931f9a3f2444193fd1cda263cb038f5523d6456cb2b8f9b1e7600e490b97d321664b3c7319888a8bb264c4c69a370ca65172beed7712e422652bb8c99713265dc4aa7879d0f365f74bb88993132e2644aa7879b0f3a426c8688995121e2c7c9928bf3269e69a4a13930f196a4cdc6a3989d174e263cb358dcb1a1233245fd8c2f2b0e664cac295f7180e2cd4c7b972b21f6303c9bb97f921aa5bec68893011ec265f4af690e1337e030c7ee8dab2266365ca3157ddb32626327eec3c50136453c1d284e72f2605240a18f91051a09c47ee99aab297171c39d9aa6b2ab2c7ccaa9856a6ef2ee458f9a5b21f6301c5f99376b027370cc095377b546600a7b2d2352ca545aeb7c916aaee3264c4ca8991060e0e94bb889151eca13fc8b0999f073a2634860873b33261e74ba84f659eca36ac4cb9133132a2c7c9928bf3269e4c3cd34942717f626448708d092b0e57a46038c0f21f6264c61796fb27424ddc68e9411266a63dc86a93451a8e57b47df9351177243449cc8ba734b668446888d252b6e4b4c6e19323214257ec8ef8dc11b5e365c6cf539990da2454b6b92d922964e629bbcd0917e62c7cd348bfb264a4d3ca138f65261e265c4c88995060e0e94bb895872bd2301c60790fb132630bcb7d93a1266a63dc86a8eab226621b448a8dab1a8e2ee4bd58fff2f3a4ddcca588cb0cb25dfc81983c5013613e427e97dd03a24d4c38f91092da25da49cd99b909aa0d4410c930b32865c348af5353974e696cd088d111b2e4d4abeeccc917e62c7cd348bfb1eca4c949a7930f284e265c4c88995060e0e94bb89587180e303c87d8993185e5bec9bb8cb5197a334c436994b12ca3424af493a1266a63dc86a8eab226636ac6a38bb932ca48eccbb97dd0e3e365ca7a8ba726a63fa4688594b90da2454bd5994b33ce45d444697b6a6ef264c48a886d2f3a5eac465877721de5a849bb90912136685ca6e92491f2e41942b0929d10b62154bcb923a9ecb) (ReplayFast.packedGroup 6 0x62d64cb95e113325f744c98b1f121e0c6cc5a81cf30b230bc3c9879b0f3a61c426f9a371d263f5c39d91c513193a4e7498d07074a436ccca88831f9a3eac8dc9607131e456c8b58333275a41b28b5d879131a15ac2089a449d27264c48798590f2632d4664932517e64d3cd3494272bee5cac5fd8c07181e43ecb7d9a6731ee687c7498d471b2e570c68e916ab46f264c48798590f2632d4664932517e64d3cd3494272bee5cacd3398f717f6301c60790fb2df6687c7498cbd1a8e372c5dc8dab226663845d39a5b34224dccaf68fbf26a248c4850995b263a370c6cb976cb16b57844cc89971326243c18d8d47318621ac8d398b52fc20fdc1fa8fb1131a1cecd1b96bd0cae2ee458f8b33131a52a498c95e11332365c9928bf3269e69a4a13930f196a4cdc68e97dd19922fec60395e921f6073c9e68c0f303e63dcb958d072d82435465e8e932b863b1c6179a109d8f34449b98d252bda26646cb84db22661044aa68ec7219644bcc6c58b5963e4c945f9934f34d2509c9878997132657844cc890f063621ac8d38cb5266e630c6a38dcb2fba2fec5dc8dab226662d44c999cb28026142ce5c997226636ac58f932517e64d3cd349427261e264caf08999063621ac8d38cb5266e351c6e58d1d2fba33245fd8c072bd243ec9e68c0f31ee341c6cb90d5339646ac5d398f5225e4fec9d08c2f2df546ae5f98cc92bc2372c4cb8993121e266418d886b234e32d46d59133180e2c7cd348bfb264a4d3ca1395e921f6073c6cb930f266e63dc9e68d0721aa672c8d78c0f279e137cc2f8d471a3a5f748d59a5501363adc6178fb135123a6cb7895791e020944adf51ab97722c7cd2d9a6917f6303c4c9898d16665af4caa912f235562d64c78ba5237648bc38f91b32c5a696cc5a926f0f36690489798f727fa1cd4c2995a323a54ff64cc831b1a3a2fcc60390fb279a615c68396c11b2e4ff2a5cccc9196a2fccd348bfb181e43ecb7d8cbd19a6264c90897f929722cd28b5cbf334d22fec6038c0f21f65bec992934f284e57dc9d08993121e61643c98cb51a8e372c6648bb9226663844c78ba734b66844b76916b2bda64da763d4bb1d8e4304a0c53fda1aa4ff28d5d6c127f9434e26f8fd70e762634d2a809b2f023adcb789234b3972c7cd348bfb181e351cd479579185e5bea858ccc9132657dcb95980135265bea8d1c9930ad65ec442e90712346412c858530da80261427a0cfd70e7626341e2809b246a3d02d20d0fb2c99632ec658bccb51b34746888d252b6e653ca1c94a71ece53d4d4a536990b6603a8b5cbf31a223494adb994f1a6234cca1c8f67109645aacd6d30b0571474e8e98392af9f5a84427876526125f3ab76cbf328224ccc6988d332872349442596f72dda3442ae5da971a215bb67689a96abc3561c43e899313225784bf497dd132e5bb436686cb2136452ca5f92baaddb2644b7695852fba265c4c895e1163e5584ae5871f0e4a2e9c617899317e669a45fd9325269e509caf48cc921a232d4b9590fb180e303c39d8b35303e5b04d478cbd19a648449808f11177250a4cd68d1326d265f439e8949351a13a42b08fa1121e6a6404d83c52f2619643498f373196690479590fb17e669a45fd8c07181e1cec59a981f2d822524d4684e9264a4d3ca13930f2bd24cd4c7b8cc91326434465a972b1e422ee468e835b261a672c86992d31a8e46aaae5c99317e62c7cd348bfb264a4d3ca1395e9199226444cb90d1196a5cac87d8c07181e5784ab0873b166a607cb609a8f197a334c90893012fba2524d4684e9261e4cd4c7b8f21285215847d0890f17726a6404d83c52f261964ae58693174e3ccc7978f37345a4b447f78fc71a26351cc448c2f26d2341ccbe93112f7a57b4ca78da1280a69048d556ed931a171c8fb598589ce026c1e29699330a5bb477b947ea35757b47eb8949351a13a4749835b23563efcce581cf26aa365c9c550b589d2137c8bf55e1ab0e26444c9890f2fba57844c6856b0b8e1cecb6e98612d7a265c43990b50d9a1b2cbf2914b2ea223b4430885911de23cc9649a5f1e8e1b2c36694b5131e21cc8f597ff1292139c487914b11da23cc47781d1131a1cec2e3856b116a22bc45b9595213653647cc85e11fe6491c04e96ab2a7208848948fae9e8f697c38c8949131a171c88b9797217e1db47cb9169108e491c7a38faea16b2644af0898d0e765612af0cb1f264a2fcc9a79a69284e4c3c5fd95e9266a63dc6038c0f21f626444c9890f2fba33245dc8997129243444398cb52e5657844c88993132e4344bee88731292243c7eb873b216a074436686cb0e0a47ac8a590e7088e23b447788f32902139cb4c97ff2eb2557c3f29375325a426c2b496352ef24644cc09977056d52064c888731326243c0e8873b166a1cbc39e97dd2902496c4969773273152068998dab17e62c7cd348bfb264a4d3ca1395e9199226444c990d1196a5cac60390e721f630bcbfc8c0f2df632f4bee956926e64c3c99a98f7343e3a4c36686cb296a2e9c9bb8d1d29023efc9a88d131a4a21cc48786cd0d96452c47688f311de47ec8998dab1a8e56dc9698dc326464284afd91df1b8236bc6cb8d9ea16b264439d8fd71326265cbee88731292243cd4684e9216a60344c88993132e243cbee90b521ce59ac4a48873351a13a439d8fd72ffe)))) (q (q (ReplayFast.packedGroup 6 0x43144c650f7878243daca6d5a93299510604081cd28814aa64cc87ef10f2660a8d3d5b12f8e332c8d38cb4a5874b0c95455d9931e1c9caec53ef93260a3c1e0909f1cfe52529d6c271275964be4cc894910e6139c9d8879d0f36426c9629a990fd6561cac294a52f265c1432c992f316957963cd879d0e6a57949f798b4a7bf0a3c1e087b327bd4bf697e9a68a26326444cc958701362664273828f08be65549be81d12d325f9436583cf1292263c8dd871f24de44c4a3f87630ebe3e5c84d94dd1f4658b4ae857e5ae0a0c741e7809b2fc95c7e14783c12e3d3c068358f96aaf345647ca4e9bab0a4b240e8960722b6396c7ca53fba73e3e527b5d46510b24a829e9c85b27a555b632689151e2a3c44d0e956d09d23daa8d5c64f12e26146466890510d6515a9b6c9971b2e44cc9b659ab87820a1ccd554019a3a4384a085a119fc6663ace8cb1f131a2ccca549034a81b5034ce85a87b50e50ecd08525dafc20fd48f452559332495492e59cb9fc6405281dd9bd2075636647a9416a19752fc9624e8982823a228f1c46523c5534643688f529a13b1e4cc896510da25243f29982a79b1a2c234868731d622e292aca5924a94eb618695eea0074c5c60752258cae245434c4fd99a3a43847ec4ed3a14a53728bdc4bd09a645eab6ac7932da9639643592c0ad070f0426f8e8732c6013c8f696832e22639498d8ed3244a116cb4f5815b02a2642893c79911c566867b099a0b2c32644cb09455224e400a95ed0e12b353a2609d8e88a8834ffc94a944125795346a6899930f2e505a93cc165085a49e28b5c4e92a65471687d96c09d272e9c98b8bf3315968de483979c9cb7394c72d4e79a7fe39e49eb56af8f3a3aba72dce5b275e2784ab1574faf0e5d3ad46c9910b8e576a8fec8f9237152e6b4e94b923ed4b8e23392e2a347171c38f93c8ab8b5714bb157f98d9a1fc492e56e397e6301c87d96e32ec5551e2e387372fe546a636592aeac9324144309648b2ff06cc11d997ea14f139c9d7502f8e6e40ba875cb1f2e6644245d35a1197e62e94a4d90fb2df54dde692914723b1576e38f959cb5272fcc59a9a92b24b5c8cc925a93a0422fec6079a932df54c767f1835727c9621e1e49886a61b4c344c854b98d9a47aac70d34f261d5f9690d978f33ad687e36387352b094ab6ad892ad2ff951768819222abc7045cb4f55e98cae301a815c5a721716a5eb3e985aa80b367c9b7940530254326a7a9aa4b2ab0c7c3f29704a603074486f97dda16a583a8e5cfd721f94dce58f9372b0af2ee458f898f174e696cc2b5aa5963e26345999aa4a5af4b5ca4a4f41aeba3d9a86fc1d122ce56147eb873b21be3feaba1cb1f2e854fe65f99439294e6a4c9fc52ad97e66a448a38f192e8e5ee495658b5b16a2642c0ed81d1f2d57863c9954eb16b265c4c998b52bc23d0476491cb13325f7427f9300afbb3d04c5a89972fba264c9ba9477aa9e1e74c385857b0ae51dccaa530193325f841fb83f51fcd3d067a095e113265f744cc98b5260213fc0e790c9352e265a980c99713264c0481598b52bc226645078f412bd2578c1d283f707ea6654739945d131957a668395e11e82264cc5a97dd1b2e351c6648bf3163e69a45fd9325269e509caf48c07181e43ec4cc8c2f2df647fc987933531ee687c90593a1268a570c4cb954f0f2632d44878dcb09ba073c89997e531c25a645d394b91a22566caf6954d24624284cad931d1b86576c6cf95b71ec24ddcd378b34a60363844c75a6f8b8e1cecd378fcca05757847a08993316a5f744cc84dd039e265c8159a97921e266426e98c306366a5c9e5898d0ad61cec42e96bd2fda427440f962eb52f266418d9a1320920fdc7d84f41963e4c945f9934f34d2509c9878bfb2bd24cd4c7b8c07181e57844cc90fb2fba62d490589971992264c6d591331e8213fcc708dcb2b92351c4c78ba72fca32d4507972b185e5becd4b9a1f26024d14d0883a51b2e570c9a892312142656c98e8dc32eda57b4acd8d13332a4ddc59a873b34de3f32d08d1331b56482c6838d112b3657b47df935124624284cad931d1b86365cbb65a9799922fcc58f9a6917f6301c60790fb2df66a5c5dc9a5b34226a8c8758b34afcb26342e397e49e83265c4c998b52bc226640e78f41163e4c945f9934f34d2509c9878bfb2bd24cd4c7b95e11332073c26f90a71a0e4354c618993122a301c60790fb2fba62d4905899719922ee46e595c931fe67bc65a8d472e565f9404d8c2f2df646a49d09a5b268a2e94aa38d1129725fe410d91a316693d0648a89993476684c44183f92f3a3f9c4c6977f10ba61dc414909ca34763ec2b596aaafcb263439d898d13262454bf291a2a3532fcc5fd8c07181e43ec66489932df668448d48d11268a551ac5ad8b52bc2266427f98b52bc266644c98f412c862634af098b51332073cd3c5373931a2ccca54981e9e83351caf08999039e137cc5a9a3b0636684c1fc8f41132e5f7458f932517e64d3cd34942717f657a4b908d071326301c87d9133122a36acd3c8b1f264a4d3cd349427261e4cd4c7b90d51b2e2fec6078d1d1992264c4c68b3329525af4c0f96c123fe4e849a395c326a230bcd348bfb181e607cb608d1d1992264c5dc9763197e6a5c9b98d112bda3494bb68dc323fa37046d78d9f351a56dc5d396af225d) (q (ReplayFast.packedGroup 6 0x575a83bc995132e41dc89683c930fe412c4c8886b30fe67ac96088ef11e63ff47e398db1e7d3ff64ca859f0e3a532c7e6875f325a3ff2896c991131a171c82e5943863667a285ccd971e9a42e2b44c3af2f4141de4c990771e063c14b448996a0ef264cc3f8991132a41dc4cb93752152537283bc9932a5f264438e92af339e1ae435d932190fe47aac68c98d132641c4c685781a03e3e4aa81c90710d6540ab78c98d10ba3ca2c5dd071229539963bb90e52295540ebce96a72fd961fe4c8987f133253144c695030b9a3f1ccdf89951cca62ec4cb587fb0fe433ccf54eb781363adcb788fb0b49761840e79a4ab0ff0c6c4c8871d30fe0f048169895131a5e041d295f5337e665427d90272642540c7e681cf0d721aec7eb972332c654bc04d84df1ce60dbc1b6958d04165bc409f942b20ee3b7c197994305715e064c8987f312a0c6c1e0902d132a5e048968fc731b63cfc4cb512d931a0c6c89699270502137c04d83c12a5e13ec2cf871d255e3f340e796d12b1a1ae435d950934c23ba4a15972322963a947ca804532de43fc97c8ed71d623b6cd2b5781932a167cc4a898d06361c74cf497892f02641ca28950301863c7ccb1938d21a6265c91f971d1ed2569a79fc9950b3e42a4a6e8f3f2b4d61fe4c889930f361e74b8e987f110264ac31d8996a8b733244c9945b26864beca1f4e579992264cc218e56ad8b50048ec95ed1a4a5db4adb9844ae1750048ec970aab8340f40a095c104254f269e496c4a173570c85c5845932e365c8999844b53b3c744cb8d9722666a7498f56efa3b25bbc9a356b9920e21acd4f541f97722c7cd2d9a693516507c5dc8b1f34b669a460396b93516470c801570babda34947df970aa037265c6cb91332a9a4bcc80d570bab6e5c2c4cb531fa68e4dbc98f502b931a1844815558b9a4a616c9085359ab6e3efc9aad2d326aa4d6485095fb268e562cd2757c3a96e50bab62c99712ae44fa7c6d2f31f194b36ae192ccaeeb5dd4b6297c2a1735044966d5ed336554567b39514b17f4f14a8c56d5a2662664c5397fd21aa5044af68fbf26a24d6485095fb268e4b4cadb8d2523b252dcc218cb5199623d4b6a5847932e365c899976d2a9a406a864d439294e43247b355c5ab8a4762ba6d74d1e2a611aae5ccc92b95406e9ac934720355d3668389952b6e5d34c23ccc9308e264ad29da530d1d4aee8a592bab107184cc41568990d647aa9d4d3c9132e63d4435895711ee19049d4913f233645a42d39689317e4b3446390b9109a214437f95bab367265c6cb913333654216872904aabc3610ca5b8ccb2bc232d2970d5b7296e50bc6925a2fb45e52b2b70c5c7297156ee42f89a4a7931c9c9e457bfabda6684bb69845a86646566e09194aae720c44169573308946569aa9a4f2329395ea4292fb312d643690892fb31595b1ea4291d925864af4b634f87a6160e9475e8f872d1a67c4bb756979106073c7e691b91cda581c47a912b30974024c63576fa2724c2cbb75829a5fa60a298fd31f1b82612c8505195b096472698f90a0a483263c92091c91f2d41ee8b498831f2d3dae7b58994ad2b37048ef52c3a1c23d32b15d689078258aa974c3c11fda0e7484082a325d1605678a8f1707826074b15c3af073966ce9a899b2b08361044ca5099931a264439b9375213258acc0a4f6b8ec62114a3f56c7ab8657b4b63570ba5a64d5491890a132b644cc9a353e997e64fa28a2c5e30bbe4512c33cd2532fa57b4c3396c7aeda5534c7393472d8d50f6bb6935524624284cad9347349e50f4b8594329f1b4d1ccad54ad9a4a65f4af6976d353a48c4818995b295a4d1a7c7cf8f1f1a3daabf0d7e1133152e6a5c8990a9074c94a419a68b49f3714d2751df9b8a477ac73cdc331cd438e6e190e2a68f370cd27536f9b3e4dbac53ccbf314d612e6e5984aa463372c91853599b964d6298fcdcb263d3c867909346af875f0c9a350d5a1aa4d1a9a1cf212685516ebe19342a68b3c849a25775af864d1298bd3172ee9625ec4b945ab15b625c6895211a422344ad4ad607255d48069009a94a7d34fa4c565441a8822652869c73521a559a61399668a2e33c148b85a87a7d26a1aa60d4c12585636643598d8a4f349e44c755a3ab465a52aedd5db132168de22f9a36aff35fe44cc502fa05e26428cfd19f303d551eaa3898ca35346a44c853e9a5fa4fa2c7bd33531ed484e1e498b2a38f5e1c8e38f90a43b4f0ccf25495b19265ac09d81feab4f26544ab95a6afbf0fbccd7581db03a2652a3bd54f0f3651daaf2c99728aa1b1427f95e52a9d54f692d8873129254f28e1cf7f240545064ca859f2282470cbef525d8ebe3ff2bf0d7e107ee4972950c72f0e323f3296ec873132a25243f293b125ba4dd48dc87b30f4e1e7447988ef21365974ac2895b0e5e64b4a66884d25424514a9d85d50bbe46a2ad0d637079213745a58b492b42047408d9177292a487422b92e924265a7c761907aae132f2c5e6970923295aae047821d31f763ecb555a0d93260f240a59787341a5a5cc86840f27716436b1b89932f0e63f4d0691393219394e4c68e531caa395c17380392f7e18649f6868d244256ea91ec98d0e76171c4cc88732a9e4b7475e856b10ba1e6c3ce88ef247a426cb70911cac7321cc47b96390d964b843439084ac73452cb1c50c5849a) (ReplayFast.packedGroup 6 0x13ec507985f039e2ee46cb9a9d25e661146d5969901365684a1b97bd28fe5ee48008ee734655fd64cb8995129258bc43592c111de23cc4c697ed2fa2634c8f397f4b0c7618c6cb8d47132a55649058d0720ee43ec58f932517e64d3c7308c0734d24fccb2698e1266a32d4a708991316a483c4838bb9132e21aca839a2133d61b2c3668ba72296696c665972b255a4d14ae18c2f2df650fc8ec959b2bda341c83b98b5241e32d44c88997132a5564a8386cb10d667ac366914b199643ec5f98c07163e69a49f996fb287e47645dc890734422e9cd2d925b129258bc6cb8d472416073c26f83c10636650c86694512a8662a4768985b1ec256dcd4e92f3308a36ac97491233196026cb4c963701da5aac96b5863985e365c6a39077316a483c65a90fb163e4c945f9934f1cc2301cd3493f32c9a5beca2398e1266a53844ca955924162644683899710d6469c9a295c3120e137c18d98c3328643349e5945130c6026cbf08dab33de66ccaf6959b23b250fca5b8ccb2ec6692c59a9857303e5d4c8e65863a0ee62d49078cb521f62c7c9928bf3269e39846039a6927e65934b7d944731c24cd4a70899524162644683899710d6469c9a295c3120e44cc4c693730e765d8cbf794b723b2566caf6954d246240c4cad934725e656dc7b0985b2d7a2174767881f2139632e6838995163e263459994a92f795566483899710d65564d11898eaab3265c43599eb1a3a41dcc5a920f196a43ec58f932517e64d3c7308c0734d24fccb268c2f2df6511cc70933529c2341c4cb886b234e3c846a38d972b860c6cc2f84df120e2ee4aac84fb1f562e9cd2d98cb17722c7c83b899710d6241c4c890fb264a2fcc9a78e61180e69a49f9964d31c24cd465a94e11a3a62d49078c2f2df6511c68391a71e42351c6cb95c32ab23eac5d39a5b258223bc47984fb06360f04c2f84df132a69ec92d894930c64a8404d98792e0a45ccd238dab1da257848ec8d25266657b4bb698452b5656dc3ce879b1ea642fcb2e58cbb1966954c3c97050502691c6d58ed130ce57848ec58cb985e26444c698cb0b8e47daaacd0771322265cc5a831b30be351c26f89953186650c86693cb28a255646cb907721f62c7c9928bf3269e39846039a6927e65934683899710d630bcb7d91a7063662d41e084df1a3a073c4ca920f120e2ee4d10925b174e5fdcd2d8ed12bc2476469293332bda618c04d94f330f25c1406080c3208e45cc7f198411ed636acd0e8f972eda3e84c2291392b6e543c09f9518aab3264483b98b506364f3c86990cd318643ec58f932517e64d3c7308c0734d24fccb268d07132e21ac61796fb234e617c6a384df1a3a5ae47e68fc92c0e632ccb19a552e0a48d475b8dab02723a7412890b92ab25622abbc31b0782137c6d595771d021edc9ef58cba0ee265cb5c8991316a263459994a931961eccc5d8f3b2139618e4cb8907344230bc435898d166652a4a5c98caa473137c3b2994306360abc15893cb2471432668e8f2b2192618abfbd7f71efe461c7b59841315154566658cb51a3a2ee458f8ba734b6263cc5a920f21f6301c5f9898d166652a4d5197bd30b65fdc7bf9514ab573474adb994f27f256aa7d9d2f31b566112c65cd1d20ee62d49078d0721f62c7c9928bf3269e39846039a6927e65934b7d8bb9174e696c4c79aa3314e5ff44cb886b244632d4a5b942f1a4a4cccaf6890711d223cc6cb98e1266a582c79095c31996632cc2d8fb31ece653cd4e936b264e55645e558cb9a3a41dcc5a920f1a0e43ec58f932517e64d3c7308c0734d24fccb2696fb314e5ff465a94b7285e349499995ed1b2e638499a960b1e42570c4ca8bb91996616c7b3994f353a4dacc659326b23b3c3cc8e5077932241dcc3f99bb132d41de4c89077312661344c699170b9a172c7e391032226264c852898f20de5f12852d893309a263483b8991322e3f1c8898993261a24142e685cb220669ecc3f8997214a3b4c8a588eb2c76264c852914b2f0e1ddc48295eb256a215475f88f323564f4c48286b10e3a5eb4a3a8fe5112244dc44693f4b22f624c4c8871d2b39624e83b899131260c3c1d29994b127265c4359893131e5764c8b910d339e3d8c36c9580b0fb0b9c01c987cb127624cc4a952f13221c744cb9077255e601435c86bb324a616402783a50136137c8f69431335609c4b83585993221c74c2c9a6f312b41744c6592591ea6492c49c9910e3a265c4358993120a4abcc4988e0b0b31af4d3d92aeaa5f265c4c890772a5e6164c4a8b3522263f1ccbd873d0e3a409c35d86b925425b440e79a7f241e30bc58f932534d24c54afb98cd120e351c43591a52d7247ac65a8ba71996609ca0f972b287e55bc6cb8dab13226394479886b2266241cc3f96c71a1248cc04d84df32465c52ab7d1130186030490984f709f60f2418783a52ade13749c2931b271e5a6c8a884bd011e03aca159080b0b326444c685c720b954be4c889932a5e17342e5910323d642a44cb552f9326241ca97879d30b2265a78fc98d0b8e63429a0ce4d01824d02919d1372466430a83bc9910e3a41dc2e68fcd255e4a844c889950e7a241c2e6987f0e3a265cc72985911de23cc78f91e72a4e4b444269137299a3e2c369932eafdb26342e689070e76158cd0397eca4bb49744ca50779322265c83b86b90ca6))) (q (ReplayFast.packedGroup 6 0x21ac9118bb9163e41dc4cb89071322631c4cc9a21174e696c43592c111de23cc4c799eb25ba43ec9928bf3269e39846039a6927e65934c709335196a5384c5a920f1a8e5b5476389651a125fe49b981d124c2561461788970e761cf439796fb1b2e416459a995d288e469c8a59aa3268a52dcc2d95c323b23d84cd0901b257a3caa9b9d07721f62c7c9928bf3269e39846039a6927e659344c88997318e5b547638d0910d6241c4cc9a2126e62cd4c2b96c1234e32d4a2389652ff262d496e92c12d1a0e948958d47131e4024cf598e1266a538490790e1185e4d14bb194b723b24af4af68fbf20366684c2d879d0f361edc732918523414dce4c898c7133241dc4cb886b26e662d496e890725825a341d2912b3442263c804873b28420394ccd946722b63e52b6ad077316a4dcc1e48d47132e241c4c898c7133268844c792dd10d64b04b46900917722c7c5d39a5b21f64c945f9934f1cc2301cd3493f32c9a638499a8cb529c2483ca108307185e5becb6a9aa3166a56bcc8556d5a1c2347465a944726865bf46d5899910d652dcb6a94851a1250044a495ed281a3efc9aa958b2b6d642eb7e873b01e2666c8ad9810a6e741dcc5a92dd132e264448398c7133221ac960968d1a8e68844c7900917722c7c5d39a5b21f64c945f9934f1cc2301cd3493f32c9a638499a8cb529c2483c4c693730b8e1cecb60944732163b1cbf7923d1a12442c66592ad287e4d148ec92bd2bda3efc80d99a130b630bcbb1590b996a41dc87d8b1f264a2fcc9a78e61180e69a49f9964d26e65b04a238991131a1cec2e38b33316a4b744cb8907318e266443592c12d1a351cd10898f20122ee45d39a5b31c24cd4a70920f1a3a4384a1083c1185e52e49a195af33366a8c8ad94b730b63b7cb3994852422642c6cb94011fb2570cc2358c7a5ba0e9483b98b5039e26444cb886b2d724b044c7968d201244acc6391392c0e43944c691131f8e137c04d958ca1cb171c39d8fcca1070c3c1d290770986073c483899710d66994b2799951f5613dc27d92c1131e5a34bb7900927fe631c19a960730f2420aa06c999013667ac483879d0f361edc962909b063e1faca5f90b5281a0b3ccf687b12d0e13a4872540da3423e74a0652dd9a8e2ee458f9077132e241c96e899934422e9cd2d898f316a26547638d1d1a0e43ec9928bf3269e39846039a6927e65934c709335196a5384907886b1e3a30bcb7d9447234e3c84b828b35354652dc8ec8d25266657b49a58f411a8e264483b8997132a4b747638d1d316a483c65a90fb163e4c945f9934f1cc2301cd3493f32c9a241c4cc9a21131e3c7461796fb288e638499a94e11a0e21ac8d38f2117722e9cd2d9705166a6a8ca5b91d91a4a4cccaf6934b325e60dc80d4f419b565b549aa8d311a66529cca788452c2a5ee47a05705932241dc4cb899525ba3b1c68e98b5241e32d487d8b1f264a2fcc9a78e61180e69a49f9964d120e2664d10898f1e3a30bcb7d944731c24cd4a708d0710d6469c7908d4717722e9cd2d99eb12925c148658dab199660dcb7695ed26964d52c1bcccb1a3a32d487d8c072df660dcad555ada8224ccc6988d332872349442596f72b5a4762865c9990f3a1e6c83890caae0b264483b89971d8e26644a48907316a21acc97970532aa0a3cb1b9a9924ae074445a998531621d7c9624f1d932241dc4cb899525ba3b1c68e98b5241e32d487d8b1f264a2fcc9a78e61180e69a49f9964d26e65b04a2398e1266a5384683886b234e3c844c685c71666351c5dc8907133268845d39a5b131e44cc6179aa3296e4764a5c8d252a2a4cccad590c91e3a4d2c9a3901d2bf6472296ec907132e21ac96e9a23131d4b766cb92dd20ee62d49078cb521f62c7c9928bf3269e39846039a6927e65934c318c2f2df6511cc70933529c22654aac920b1322341c4cb886b234e4d145dc89071f562e9cd2d92c111de23ccb4699eb141e351c0e791332b86628c1e49a6f166a6a8ca5b91d92b3657b4aa692312142656c9a3976d25e636acadb84dd2d323d84c2d809b0eee497c9ba879d0f661edc3d394372d5640f4cce87e7209620748d086530e5e515c861884d3061667650784dd316a026ccce83c9286e30bc0e78995196a2ee487d8c07132e2fcc58f92ab12a229044469611223e4adc1fb83f52eba4c6cc54945130814aae507947f20020aec9559451071a4a94a9d8fb71f3a4b7c9fb58a3a0ee62d49078cb521f62c7c9928bf3269e39846039a6927e65934b7d944731c24cd4a70899524162644683899710d6469c9a295c31772696ccf589072266263459985c70e766a8cbf794b723b2566caf6954d24624284cad934725e656dc7b0985b0f4e652cb5e98a2a5bb2ee458f9077132e21ac483899130c63eac5d39a5b185e351c4ca9559241632d4c5a9a7b24b6252496e92a12c5e5fd4d4e89912ab2618c4ca925b34f64a84bfa9077316a265c96e849f1292541c4b2886b258223bc479968d33d613ec4838fab30be073cbe891e728fe40043af888f2e723b9c84d8f2331625aac32c993d2a1e54c4c6499cab53b2cd4d51985b1a0e41dcc5a920f21f62fcc6038b1f34d24fcc61796fb199650fc8ec8f612b6e0f24992934f1cc25934a2398e1266a53844cb886b234e4d14acd95ed2696127c24b89951292496c4838fab174e) (q (ReplayFast.packedGroup 6 0x5cdaba6cd072e99688665a8d07132a631c4cb886b132268849058fb31d8267fc27b84fb1d6e63b46838b1f264a41dc5f9934f1cc2638499b8c0721f6631c7bd94e1132a482c617899710d647bc5d3973327e65becbe38f4d131e50ec48281cf1a8e44cc9f196051b561964b8a9873119a4734d3797c32b3657b47df935124624284cad93471b2e5db2c76d8ed120e3eaacffccb5318e3b047d99a21132267fcc614fab9f56263aaf1c997163e5ccc8c4d6b9174d63b6027824d039e137cb889a31278a63b48c4845b2bc661f2d37cc2f17e62c7cd374eb7963e4c9483b8bf3269e3984c709337180e43ecc638f7b29c230bc4cb886b132647bc5d3973327e65becbe38f4d199250fc4c7943b120a09340e78d472266137c9f19605278a396c32c96ff2e2a61cc8ec88cd239a566caf68fbf203a56dc7b08fef34df3b448119a6f166967fecff83c9009e09340e784df06365c448d78eb7205a0864be0949708b60b7ac61c9952416264c66498c3318e0934683943f2b324764d48914731895666a1f9077039e351c58f932517e64d3c73098e1266e341c4ca98c706364f8c85591af185e36ac26095991b2e57dc99e972b2f8e5dd496658c38eee241483b81cf318e43ec603899710d62fcc58f84df06364f8cb0298c327ca30bc32c896b2df65c549f997a12e6651445d3871f23fa56927bdcc2f2bed4b36acd92cc9d833ecc4ca9a21241626446a38b1f264a41dc5f9934f1cc2638465a93371a0e43ec603899710d644cc4c68b3329524bf49f9964d29c23b049078f7b2f8e3d346178f51131a2654be885c7132e21ac42e92c1254242747a490e511e655cc40f91449ea3332ca1f91d92b3657b47df901d2b6e3d84c2d976333a2241cd4f8ba69ef72fcc58f898d29522ccc97e93f321f630bcb7d4ec1932624146648b1f264a41dc5f9934f1cc2638499b90fb180e2634a548b3325fa4fccb2694e1132a482c0e78d471a0e631c4cb886b2266137c72d8ec11f5630bc5d396fb33a25f1cbb18f4d2f86566caf68fbf203a56dc7b08fef32965be2760c31b132a265c26f93cb131a264c42e8777120a5f442e3899710d64b042b5909d0e7623cc94e881f10523b047bd8f511e695666ac995993522451c9cb98c49f672654d10899713223ecc65a886b318e25948628993079209340e784df278a396c483931d328d3ecea8386cd0d9667b2862c995131a695466591ed241e2c7c992907717e64d3c73098e1266e43ec60394a916664bf49f9964d29c2482c0e78d471a0e137c61796fb2f8e3d34a1f91d92b3657b47df90c5174e6744bb18fef1ec256dc0e7899534aa137cc63935f1b2e3eca862d8c7132e21ac47b90c5343663b2d2ac9972a0e1b3436599eca3db265ca8386cd0d964bb2d10d077039e2c7c9928bf3269e3984c708cb5266e341c4ca98c721f6301c4cb886b2266347426f831b1cb668841268f7330f25294b88960523da69547d09147008630bc32c8fe32bee5384b41890524fe265c4ca894924b621ac48288bf2a3651fc4478ebca4ff22fc46688cf225e642475b84f709f63eac985898f174e00e40da973324fe4fcc08b96fb30725a7c664845b08964a12c1ccd472e565ff4a0895ed1f7e60e480e4eb79d6e684ab41c3c50636073c4c9971b205a5a0ad10da21196a2c7c992907717e64d3c73098e1266e43ec6038b33131a52a497e93f32c9a53844c885c70636137c68e81cf1a8e341cc63899710d644cc483873b31d2483c1e08c2f2df65f1c86a962b1f5667ac4c78ba733a25cdcbb197c31a4a4cccaf68fbf203a60dc2b587b329da4efca6f86191ff20b3cc3e562bb1d226342e3831b09be26544cb886b279658ac6838d1d163e4c9483b8bf3269e3984c70933721f6301c599898d29524bf49f9964d29c263a461796fb2f8e43546a381cf1b2e570c18d8995132e137c9e583c1205a631cb8d873b0b8e21ac8668d311a663f544258dab295a5f0cbb199d1174e23dc8d190aea19b433483b81cf342643ec58f932517e64d3c7308c0716662634a5492fd27e65934b7d97c7120e638499b94e1318e137c72d8d1d1a8e265c435913321725bbcabb94b72366591ab15c98f237623dcb1590aeb1d3241c58f932520ee2fcc9a78e6131c24cdc87d8c0716662634a5492fd27e65934a708d1d1a8e341c4ca899710d644cc66498e91f5630bc4c78ba72df66744b9b97c72ec64354b7697c32bda34947df974d203963a64c689930ad6332439d907717e6301c58f8b3329524bf49f985c70636137c4ca899710d64f2cc749077039e365cd0990fb163e4c945f9934f1cc2593448398e1266e5384c6384df1cb634746a38d07132a265c4359133185e5becbe3943f21aa570cb778d311a66212cd178dab20920ffc74498092a32193434c8f5933fa066cc6b58e9931e46ec38f88f72ea663a4920501da03a48c48508d971f195bbe6cb90d52b86504485c95ed1b5655341ff92311d1240c4b7f96ef32b53f56a538e5b08e2052c1478fd5310a51ec2108e88b443341c68e8cb5163e4c9483b8bf3269e3984c70933721f6301c599898d29524bf49f9964d29c22644483899710d66a7c5d399d12d825f1c86a9737131e137c0e78d47132a631c8999a211326332c9af920f185e36acad698371b2e50ccaf692d32b864652d10c99710d6171ca5c58c7932e) (ReplayFast.packedGroup 6 0x5b04bc3824d34420e944cb886b060e529404d83c5278a013cd4796ff22ce583c1389a19050e3ae427482091d1e59cc9c382c91d1206bc46796bb23b54f1683b98c72d8252946d583c5013668848708d1d131e484cbc390fb163e4c945f9934f1cc2301c5d3973327e65934c709335196a53841d28d4719925cac9e281d122ce30bc1388fbb2df63a3ca2d963d078a026cd108307318e26444cc824d132e21ac4a499a9216a475cc9098751f2a4134a82563d9a125f1ca0095ed1f7e611a9e2d07721f62c7c9928bf3269e39846038ba72e664fccb268cb519925cacc6396c1294a36acd1090e11a3a24149098999049a638499a94e11a8e265c9e29147268658f4d109213131e2644cd48b35185e41dc87d8b1f264a2fcc9a78e61180e2e9cb9993f32c9a638499a8cb529c23474664972b344243844cb98c72d82484c4cc8905294a09349e29147268636ac1838d472df650fca4294012bda3efc9aa95b71a4a48447f79763206a55b4901563d9a125ff4a0095ed1f7e611acd2d9a513315bfe9e29810b51f6884b359008a28f0934d489147351e5bfcb1e8f6f1f465402909c98f2d82631cd10921330be0c3c26181cf074a5a2cb8890ab238e13ec13896a2a42741dcd1084c3131e073ccb498c72d82093490998c7131e5b04d1099ad131e2644d3d925b271166b6c2f830f039e09341d284df2d165c447559563238e57d401c827109f666b2909c9932426539424f913ca9cb0c3c1d29887242640f42528e8f27665392b60da2120ee2fcc6038b1f174e5ccc9f990fb33a25b0465a9325269e3984b2694471a125f1c91e8993241e332ca1f91d9257a638499a94e12586351caf68fbf315a406ccd08c2f240948f6c568991132e48f483b98ad17e6301c58f8ba72e664fcc87d99d12d8232d4992934f1cc25934a238d092f8e638499a94e13442351c68e940121c24354af68fbf203656dc69297c3185e5d8ac56d077132e44ccd108bf3180e2c7c5d3973327e643ecce896c1196a4c949a78e612c9a511c68497c7315a264c9078ccb287e476495e98e1266a53849618d472bda3efcc638c2f2ec6616c0e784df1b2e5efc9af8daab15b41dc0e7898f3442130ccb48bf3180e2c7c5d3973327e643ecce896c1196a4c949a78e612c9a511c68497c7132226342e398e1266a53841d28d47132e21ac8998905315a4b84be8877710ba30bcbb197c325864af4af68fbf203a6684960856b0e763c64479960135363fbca778cc92d2e4b2a970cd4721f63474a0090e121aa57b46178fbf203a5d8c97058ad932226342e3899710d652e2a23ccb520ee43ec58f932517e64d3c7308c07174e5ccc9f9964d33a25b04a23898d31c24cd4a70898f1322351cd108997315a6954c4b9077039e263cd10898d318e26441d2899710d6137c86d909d309626342e39a21318e41dc4cb8e6d2d2e40248958fd73189612ed1892c121ca5a34b03984aa13b26444cb899310d646e4479898d10ba1ddc48297d10b8e4274c1f88290b56231432992ecb15b3b1c68e90e13352264c665920f287e4d0ca428c2f28025d8caf6985b1f7e62b469295b7203566a64cc90b7120a265c4a485c710d666a4b3591b90f3a1e6c47988ef21364b148bf87f30fea1fe44ac90f92dd653342fc8f8f2ec24f82a81c73b2a053c664c6885d19c26a3c78c96ff26ae490ad2ac991131a625cd2a91ed131e631cd1884df132226342e39a21318e41dc4cb886b0e76394c74d5897a0ee073c4c79a21098665a465a90fb163e4c945f9934f1cc2301c5d3973327e65934ce896c1288e2634c70933529c226446a3899722663474870989734422644841925b131e26444c685c72712264ac4bcc2f2ec652dcc4b9775280257b47df901d2b6e3494c5690e52106581c664915b1fe94e2683b985f34420c3c4c883a5132e66a43ce879b21364e249ad96b11f0e0f0c9bd56b18986073cb0e98af27364ffc83c96b0b44368844cb886b2445688683b8997318e68844ca9569231232d46a38991313a483ca528dab163e4c945f9934f1cc2638499b90fb180e578c9f9964d29c2347468396f9185e265cd1089991322631c4ca9569231232d46a3989d294a36ac43598bf233d5be6665972b2ffa4354b7c8d2523b250fc61796faadf34cccaf68fbf308d475e0a0907323ae0744c24589d985e41dc4cb8999132662745d38cc9318e2654ab494a51b562c7c9928bf3269e3984c70933721f6301caf193f32c9a538468e8d0710d65becbe3943f21aa467c6988d332872529c42588452df258548ec8d25266657b47df93552e9a4fe481196e11669467e6839077132e2654ab48d1d163e4c945f9934f1cc2638499b90fb180e578c9f9964d29c25becbe390d5282257b47df9846a31330bc83b8997132a6884ab48d1d1a0e32d487d8b1f264a2fcc9a78e61180e578c9f9964d23122634a548b33233e5b04be38d4713223ecc9078ec1199650fc8ec8d252666638499b94e121aa57b47df983720353b066179077132e26644c690b7132a55a45998bf3163e301c8c494a9233e3ecc6838d1d264a4d3c73098e1266e43ecaf193f32c9a5384b6097c721aa21acbb197c31a4a4cccaf68fbf1d823d4c8c192c10ad63f6cd124ec1ab6e406a7d9c5c71326265c4cc886b297162fec1a94a501360934980956d317d46264cb8b1f2312))))) (q (q (q (ReplayFast.packedGroup 6 0x620e9069a9f131a2ccc4ca9547199626445dc9743278a1cdc483941b163e4c9483b8bf3269e52a497e942731c23dfc9289a41266a609cc4189951f4a44bc48393c520ee265ca8e8b1f29524bf4683920f1efe21ac8998bf31a3a64246179a891d92688c5d3546d86360f044c684db28da0d6cc208f6b013a41eaaa3c98d353e48347d293c5132e0f0418d89912c86551c238828f09b642649e2898d241a3e94aa3828f2c8611c439b85c71caa265c1b2835b013a5ed43b688cb28960ba43d5962105bd551e4c685c7278a5924aa38905132e21aca3a945f2f6a45a47cb87b30f723a8c42c940911d62324bcb94cd25a23cbc7d45a9fa78a264ca3b8996ae17438468e943f2b625c2ad44d251351148369068907132e21acd4f5573920e265c4359a9ea41b48344cc9573131e617cb6698252bea13ecca483c934424ed49a4907709864f144cb886b039e5e44cb59a10a6934f14a3b8996a76b0c3c1d293b526916886ca49573241a2664c1295f52d9a263c9e2930d344209cca0e5949a78a265ca3b8992b04b55ccb668991304a65248bb9283278a25c44cb886b120e195cbc89a3931ca629440c888d306545deab98991304a0f249e289070cae1cd487e980b283b4f144c88735283a241c32b868f12e2265c43588e128aa3c8ca63987122ee1dd4a465949ad9a264c4c89825932e4f144ca9375304a24144b8886b11d223843ce914b3292568ab66c98f2d9a5b3c90689992ae62644afa831b074a665483b84c3278a265c4359a21039e6394cb0827104e6458cb468e73201204e4abe56cfa78a265c43596cf32c232d2b67cd1d1a0e2c7c992907717e64d3c5d39733284e48344cc9573185e57dcd3396cf304e5b344ca95e52d82642466598fd1b56483c6a3899722665cacbfe94112bda3efc9a892312142656c9a38d972ed95b3e4cb9477278963f618d83c531fa0a3c23896cf31095796b6695e52a974f144c88907132e21aca2a99eb0dce531aaf2d20d133255cc4c88907278a195c39a90fd06360f14bf084db051e5794aa5907ead9b4f144cb94771325652632a9948a41b561c9e24ec9a64a2fcc9a792fd284e57dc6a38ec92cfa610aab9d573241a5b344c859a593265ec49ba8f929d9356c4a0895ed1f7e476469295b7203948369068ec92ae666946d583c1334e620cab959a7932a130c1d28991334e6814b734ec9aae63b249e2520daae64f147648992b11b136c18d83c1311955ceab989992b0e4f12d4bcd1d2b6e653ca1c94a71ece53d4d4b5573863666946d584db131a4f144cb886b2ae60a3c1e0920d207a0d6c04e89910b8e446439b8471328e621416f89052fe643d4b248fa72c42184c30a86172f6a1ecc3dc93a30c9e23aca4e88c4aae74f144cb9477132544669e28743261a446483f59a5a78a2634d4699a52ae62644b66c999131a4f142d789970e6e171cbe896cd2496250c90c963eb44313ec83b985f074a130c4cb886b039e488cd105573b34a56744c89573131e264c1e096e7278a263439b85af0b8e492cbe8830f20ee130c4cb886b120e43940e798832f2e647cd2856e7a78a263439b85af0b8e492cbe88971132e21ac48397af21ca61c4bcb87752dcd6946d029a51328d55cecd28ec9278956764ca9883931a4f142d78971132e21ac4838743316e26442e398e53106492c47988ef2b3a5e5c38c92192dce55cc9638faf0ede1bf48888f96b34b66944cc958727895236a4696e6ad53241cb5459a5931a6694909da8d2789669658f8ba72e6e669483b90e12426483c68e932517e64d3c599898d29524bf4a1398e11a8e30bcafb8fe11d26582c9a18d093212365cae1943d19966834ad896c4a6872c7c992907717e64d3c599898d29524bf4a1399a5242630bcafb8ba72e6e3a4cc708fe12c1626446a390e1241e34749e2899722665474a1e8ccb23fe4d0cd069485280257b47df935124624284cad93471b2e5db2d06cb1f174e5cdc83b8b33131a52a4749899710d66832a1ed3c528ee265ad10d96b1d1d6696cd2898d351a4f12cd2cb1f174e5cdccd28d07132a484c9078d1d264a41dc5f9934f16662634a5492fd284e638461795f71fc23a4cb059a21199656c486a8d471a3a265c4359223196a50fc8ec8d2532fa57b47df8d9728796836a1f922319695b061e093c5132e21ac6988d33287254644259a05328e3c447f18907344d68869e29477132d66969e2899524b6265c4a497d71321484e4c9899728ee4f12c63cd1d21c2516c9079342a78b265c9e288f710d63f029e2c997278a21ac91153c5a0ee43ec58f932517e64d3c7308c07174e5ccc9f9964d196a4f14665972b1326483cc63898f132e484ccd28ec71a125ff4d1096c1229e0934d068dab31c24cd4a708d4721c23d3461796fb287e476495e95ed1f7e611acd2da2120ee5b048a798c7049a263c9e29a0d1b5643ec58f932517e64d3c7308c07174e5ccc9f9964d196a332cb958993241e484cc70933529c2351c68e90e1268630bcb7d943f290a5004af68fbf308d4f16c639077131e264490989992d825e1cd10914f049a0e944cb886b120a4f1476389652ff266943ce879b229661a484d8f9d2d1e5a3488e99651f226644446998b04e266c48c69a8f2526077c9c097d907fe101c9c95a8fa272052ccb48f950426101474453c5920a631c4c792131332) (q (ReplayFast.packedGroup 6 0x484c27f978934764f3cb9090ab07f226548be91e9131a468c44197532f2a1c7c909842d31ea44fc7e69169242a166c3a08731109a560c8619988a8e72644909989b1326265c18d84ff2f12515647b97b7221959264c696490e6e484c4c784470ad6195ca2a8fcd34a61b0c36287190e4a4b3cd4d976128e64a2ac4dd21313225c0c4cb84ff131e21ac86c8993120a626cbf390a307f20fec8f4831b2f12264c4c687370ad6515491286e50dce3d5cbda589bb1362c7c99289912e0640a45f998e1269e2e9cb999427131e50ec909899721460fe427f83fb23d25cdc9289a4131ee2634a548b331b2e43646d5939f132644cc18d97891a8e347460384df039e5c8487d9035185e265468396fb2ec6558cc8493a12b96570ca088d2526a2587ac4dd21313225c0c4cb90a307f213fc1fd91e9131a264c4c7890510d6436418d978931360e941ce90c12aea484c27f89912e06265c85190d313225c0c4cb92132146263c1fc84ff07f647a44c9999f131a4e7cc0d589b93225c0c4cb90a32426667c4c783f909fe0fec8f4898d273e264c4ca951d0e76606aab1d4a7309e558c89c855f0c26626c9eb581ba42613fc81484ab0942396c24c8165088e265c18d978929a25614cc98fcd2f6e3e643ce981b2c0e5d7cbdd91491f6a39e404c920903d23fe41c4928ca147263cc2f921302ca111c9cf831b09fe4cb42338455214642ec90984ff06364f3c90984ff273e263c2238165265a119c22a902f214542ee4c690332f4226541d197f12a3a0aac85d92cf0366565a851c98f30be0c6c26f93b3039e428c25f97c10366091c10c92cf318a4f5c0198f1b26255c0e18d921309fe2644bc497030e3e4f74b8c9943132a4abc7e6945103a2434c39d873d1dc2263426f9051132e61e4b43886d24b649a4a99984127814f764c897030e3e0c6c90984ff2f1262d49ee90d31f995c0e4c8970328f2484c27f90d307f20c6c1fd8fb1131a265c1f788830782263c2239789087210c44838fcd2c0e5fdc32b941b1f86590c88791232c8a499487f8fe3344e40f2bfbd21313225c0c18d84ff2f1251e48698fcd2c0e241c21c97f7163e4c94d34918f174e0fe41fd8fb116662634a549317261e30bcafb933523c62ee4d2d93e92c16265c8998d9707de36ac44197191a0e2654907898f088e351c68e9aa3314e5ff486a95c326a26a5c68e98072d7a5c5c65a9645296e50bca8c8d252822587ad4bcccb2dda610caf691d92eda3494c73903132b65cb46e09433352e23d491c5a279f46689abfbc991242651e44cb97032e322654a8e84ff21a6478c1fc831b07f63ec44c697890862241cac28fcd125a1b34bfb51e3a4260fe427f831b07f63ec44c6978920b951e690984ff06364f3c4c88997242613fc4c7970332860e8cb8c8995305a5474a3c921309fe0c6c85184df088e478c060809b32c645749e193e6a8f326344c893dd132e484cb819719132a54744a4925b10da13fc4c78907305a650c18d97890e7647dc7e6999b125a1b34a3c816702d210d4bfb9963249951e639d921309fe263c4839451132a111ca3c908f277a50d4ba29a7520020aac2cd8f012ef55fde4cb91332426365c6a38d1d185e2c7c9929a69231e2fccd3394272bee2ee45d39a5b09fe650ca28831b2e32137c4ca925b12920f04bfb9a8b2c16341c9078ed1314e5ff486a95c329a232d4a5b942f1a4a65f4af6954d2f125a7439d90fb180e6a947b3994f25e6477c39d899512924aec2b596bd2cba5364bf485e71eed477ea8a936f1b82477c871903126da36acc46828f1f4a51b2b81c991316a484c27f831b27ba5e241fc83fb23d241744c653dd8636484c27f978927ba5c0a909d2131332561c9e24f2bab6250fc86a91d91a4a65f47959358a41b067c0d09264a427484c9068e5d278a578c4b89a9f2b3a26441879213310e3f1cafa95db131e13ec1e4902d20ee130c4cb886b261a241c32b8735039e67aca2a90fd22c6531ca4a9080abc7484c90695e31cbb397472a81cf3209578e9069077353e56744c893c5061e484cc438fc72bea576c4c7813b185e2c7c9928bf3269e578ca1395f7174e699c27d83c9205a0e94261920f1a8e3dfc4cb886b17724c3448386570e6a561c0e7922334b6332cc13869521fa458c65a9a8923fe06fcbf094951d52631c6d58e8f2e160ce46845213ab3a41dc4c6920d1322484c4c785c7278a073c8b1915aab3b5674ab9920d1cba39540e79905849a137c04d9904aae755ccd46959d132a483448393c513221cd432b8695353e43f44cb951d131e04ec0df954b2fc30f2418d902d2fc242047f684fb319210647335a8da61a4f12aced59d278a2634d46920d1cb23974c41898f270204ecd4f83c1063640b44c893c5131a171c4cb89952a8e21ac4839a7d350e13eccf592c122c6680c0cf81a1032e55accb69286b50f2654aa3899120ee265c9e2951d131a171c39b988334fa36ac68e9a9f241e332c58f94a916664bf49928bf3269e30bcd33933d1a0e509cafb8ba72e6e6a1cad883c1063640b46a3920d1f4a650ca2890b9278a195c483920d1cb239744c79381027626347d2899710d63c4ca5d855d0d323cbc7a596072b12066c0cf81a1032e5ddcbe492872ad542e689790b8a50f632494588cf250d69f69068e591cba263c9c0813b278a69f40cf91632b11) (ReplayFast.packedGroup 6 0x5c0c969578b933207448b3978b1ef96916273899120521cec2b58e9b06d60a14d225439920a50e2979c9912e86265cb818999132a2524436921325e609341e2809b23ae6a4c7828f090d965b5c880958522fe61249cf831f0e7656e4bc98f95034a4a5ad49d74325e652946d589912052265c1269703133226544a4809b23ae484cd499367273e602468e8d072f9e32d46178b1f264a2fcc9a78e612bee43ec6038ba72e664fccb7d97c72822638499a94e13212351caf68fbf306a55b4901898f088e64d4971886d25a656dc69297c32ec640d49808b351ee6171c39d856b23ee13a4bb984d525921b34ba294bf2c0e452cbf496351f2e4b3c7d181b3036e58a49e85a9393225d0cb818999132e5f3c65a92f3049a26544a4809b23ae6a4c6cb8cc9185e2c7c99289912e8640a45f9934f1cc257dcc70933529c24bcca528dab132e0934b818999132a252404d91d7122a341c87d8c071a8e3474909910921d61cec9cf93f32b0a6024b7d90b103a26424a08943f228e6462d49da930e3e4b64b1c5a93966a365c6178b1f264a2644ba1902917e64d3c73095f719925cacc70933529c252946d58d0721f6301c6a397031a3a484c5d3939f35266024be3943f28b65044ae195ed25a656dcba695c51a496466ae19918a5e74bcc6838c2f21f6301c4c8974320522fccb818999131a43ac9f996fb2212263ca1d94a916662c7c5d390231da2265c4ca873b2b0a1b2cbe78cb52f864c949a78e612bee629cc008d1d1a4a65f4c7093352c1643546a395ed1f7e42dc2e392132e8611a41e089912e0626644cb95850d9a1b2c0e8816510da351c8a592c9282e581c38c8725340623bc8fd95b725a636ac147814b09ce5ffc8539885207a43dc0268ff32e3e3aecab352f39a3a351c61790fb180e2644ba1902917e65c0c4cc898d21d64fccb7d9109131e50eca548b33163e2e9c8118ed1132e265439d95850d965f3c65a974d1992341cbe19325269e3984afb98a730023494cbe98e1266a582c86a95ed1f7e1b340e8921302ca4e7c2e3886d2266365c96992f31b56604c0a584e726de429cab1914b26d64b24a0b8f672c0e680c7fa5743ae062664ac39742af9f26544a497ceb02f26542cf8fc729ba605cad35743922a2644b818999132e5d0cb6b92d928055d0eba1942f329e265c4c79213088e593c27c84fd28423f1cd3283a5060e5c041e0891513225c0c4cc90d1087610dcd0c8e7321be5f8aa01d14b28055f8eb7e976f201204e4bf1961d027e581cb689810b29f2654ba1942f132e43ec48a8d47185e2644b81899924263b8c8988cb51b56653c6178b1f34d22ee4a4194cf2bee4c94c668995132e2644b818ee3196a5384a179743242644c46d5899910da026c98089491a0e365c87d8c07122a351c68e91090b8e42dc838873b0ad6531486596dd23ee5af44c78ba725922fcca0b86cd34b61c6439293f311de5824b7d99092f8e570ca0895ed25a656dc69297c31da242fccc19a0b0fd252fcbdc98a927aa0b842cd92272cf217b4800919cb29f40ecca796d72871653e5f98b35163e69a45dc9483299e57dc99298cd29c2341c4ca8d97180e5c0c68e898f174e696cd499aa32f8e5f0c86a8d252b8665f4af6994f25a550e6a0192d92295653eadb994f1a6234cca1c94a71ece2114b0a94f52eb940ee4c890a9207542fe4ca84e9125242fcb55884d25e25bdaba1d42f132e5d0ca1096452c9d5d0e6178bb9131a2ccc8848ba7131e5d0ca1783c11a8e265468397fd2e0626644c694c513215ff65f99aa31b2e34746178b1f34d24c94c668bb92906533cafb90fb131a52a46038b332e0626648848ba720065becb05920f314e5ff486a95c3132e25242b589910e7641c485b85c710da2454ac290cb1dc65b743669417196a61849648f8511e65f0c38c91fb1a4a566c86495b725a636acb25828f09ce22dccc19595063e4f541ad85e123615916909970313322634884898f088e15ac4c8873b216e171c1e0886d122a4344b6e843b2592666c80496450e321c9476f9673353645aaa17d703132e2644c5a90a92e02265481dc99113321af481d54b7abda52dca1796c8b23357b48ec9918b46b56dc9ddcdab25a55c06b8189991322657c38e898d2e023f1ccdf59199a4a56dc969574d9a0e572c692974cb2bf264435e995ea5a74b4c4cb8d9722666462cedc03333b548b6909898f02ca401491699daaa27264c0229512a883484c4c78165088e4e7c4ca830b09863aaca209381277668d2900d5b7329e34c469994391ece212cb7b9200a6533f2c9945483a90643b2b81d703242613fc4c894732e322654bef8dab2052265c89999af1b2e351c68e8c2f163e4c945f9934f26ce2e9cb999a672dca5cdc4c694a916663a4ca1395f72c16341cc4d8ccb23fe522c86a95c326a2650c1d59a3b273e263c21699350782483c18d971b09be073cbcf92cf304600ccc9890c7229250fc04c91d91a4a65f4af6976d31ce40c4cad972d1b8250ccadb980903526352c4dd213132213fca3997032e322654cd796e532860eac9b39935085a626cbef899710d60c6cbc489052c91626e909939f131e0f0418d971b09be073cbcf989b1ff168ee9099367273e263c27f99af085a64d41e089970636547425584a11ff25c6cbcf989b813248b49675473a8e62644c4d89970636))) (q (ReplayFast.packedGroup 6 0x21ac8f5879b0d765354b9d898cb2bf2654caf97a51331657e4ca83b33042657c4c657a5a9fa4584bd25333b086483c8ec4e8387020d747428e8301bd504618f9602aa1f04fca87517ba2f62662788d1cf1e225042cabc09b32ad504668e8d07132a50449999377309d45ce8b995e6a1e743cc4c651cf9a0e5f1ca1f8d07132a504499991cf225d43ce87991cb29ed566eacd92db32f946664cc970310fa4664931526d932a5c0c8b4926d20b65302b81d7031332561c8c789912e021c7c97989932fca593ca108fc72da2409c0e89a65060e265c90996fd01360f3c4838433086e544cd0c98112e6a04fc7395701931e463cbf292f3132650840618fc72426593c27e9701256669941d28307088e265cb81899913220f3c483843b086610dca899a191ce6459c7ce81392fc65d94c6c86cd26b55f96b81899513225224909899525e6264cbf2899126ce263c8c783cf009e11a4d3598f323aa0934c7c809b049a5e1c8b38ea1028a5d3ac6cd72331b15f96b8189992b0e351c4cb97e52076365c68e92f31996264c9078b1f34d24c9461798cd267a341c5dc9483299e57dc87d8c0717e64fccb7d95b121aa570cb818999242626548848b351322265cb6b886d12925d4c917918f11ee63d489892d9282e47346d59723263232d4c1b8ed1296e4b4a81dd70320762652bf2d0fb25e6332c4c9920f163e69a49928c2f319a4cf45dc9483299e57dc6038d47132a5c0c4cc8997129221b46cb8d07231e3474909898f174e5f94d2d8dab2dda265c4ca970320755bb65f993f32df656c4b7690d5269a57b4d518c2f132e341c9798993241e5c0c4cc94d1306e4b4ad51d2d3166a60dcd5188f5284a610cbed91d9239a3494900518fa31e44244c6518fae0626648c7896730524bcc4c9900310fa2634a10830713223f1c3638737246e65928c7d82925e6264c9078ccb131a52a45998b1f264a4bf48c78ba7262e5cdc4c790032876530c6179a8b23fe68c44c890292dc6610ca42940133a64cd4c1398c71a8e57b47df94212422593ac14d703132a60a4a448990b053265c68e92f31996341c4c694a916662c7c99292fd231e2e9c98b9737131e400ca1d94c321f6301cc148c2f2df656c44c9920f132240a45f98ed13086476469293331a8e57b48ff99d3266a609c7908d97269a5c0c4cc873b29a25614c1b81d125a636ac273935ea0075c0c4cc958725e6332c87d898d29522ccc58f932525fa463c5d39317180e400cb2694c5131e2fccce891c523fe674c99a98272e6e264c9078d4707824ab4b279889318e30bcd519843290a5004af68fbf2423264439d9703133243844cb92f31326483c68e921329a210ccad7985b333648448ad8d2527de68d2900cbb9174e48044c752ad9a3a4bcc66590fb131a52a45998b1f264a4bf48c78ba7262e301c801964d298a263c5f999d1238a47fcce99335304e264c90797371a0e4ab479089951a8e265c89997031332365cae18c2f29a25bb4c1b95152bda5012a62d70313322634a628990a5e74bcc4c889972e86493cb81943913315d0eba19641131e5e1c909939f01360f149798991132e5c0c4cc86c72892259c436951d24c226548be83a5229e6534cca99d71d12659446786e921d1590697989912e0626644c696411cae4bcc4c8898d0e6e5c0c4cc85c72e86265c363944912ce21b4cb2d213131e111c9cf8995074a65949e391593299395e97989912e065222979c991132e5c0c4cc92f3060e0e94cca8e57223650e272bd7432426263c9cf92f31cae40cc04d824d074a4e74ba192f32426263c223939f1cae5294b81899901360f1412683a5060e265c436894923ae41b4b399875332e13a485a81d1120a3b8cb5999591ec94e7621b93b31ce661949ce834d3265395e979830713220e94cca89972e06266472b911b2871395e90997431cae11a49799a650782263c0b298e11b560a3ca74909f2ffe5c7cced9884b1c3264497997031332263418383a5332a6384bc586cb23ed5e2e4c897432052265cb81899912922634979898f24264e7c72b964f34ca508485b8307074a665421b9a192f161cec2b58e9b1f9a666cbb987190e4a5d943fb9a9b2a7d638658f932513225d0c8148bf3269e3984c708c2f2bee4cd487d8c072e0626644c690eb27e65becb0592f3131e50ec5d397371da2629cc6390e1132e351c68e8d093002365ca0095c32bda4b4cadb8d252f86534465a5a459d123e5272bc9912e0626644c692f3060e0e94cca8e570d9647da72bd7031332265ca1c8b1f264a2644ba1902917e64d3c73098e1185e57dc99a90fb180e5c0c4c690eb27e65becb0592f3199247fcc639213060e0e94cca90e11a8e34744c78ba7273e50ecb9b8ed11cae5004af68fbf348a351c9798c2f21f6301c4c8974320522fcc4c690eb27e65bec58f9325269e3984afb8cc923fe263ca1d8ba72e6e3b4472b94012bda638499a960b318e3efcc865a459a12572c69295b725a669146d5590d93225d0c8148c2f21f6301c5f9898d21d64fccb7d898f28762c7c5d397371da2610c979921325664e7c18383a5332a43846a38d1d321a264481489972e063b8c65a8c2f17e6263ca1d8b1f174e5cdc768921302ca111c9cf898d13323fbcac99a910e7647dc74d86cd2ee63a9c8a592a7297d6436c868d252b6e6a4cd228daab527) (q (ReplayFast.packedGroup 6 0x445ca03947eb403484c8b0899535026804957899710da5c0c4b29783305662ac22997f10cb25a7c15195cd2a464ffc075849322b9430e95789972f4621b44c88f1f2e062594b5399ef316a484c84690c3088e62cc4ca925b1292416c2cd947f254a40043af97f131a65fb4d4097a12e1e10f2861c99710da5c0c4b299ef211a5a9c4c89a7b2426263c38f9109221a4b244c68933124e1cbc39e9161303a2654428884d1452430c97f9a390ebe19fc95f98d2aee3265c9d1898f0e3e5dc2bd1d2132f46073cd3c57a38636264478f92af316a073cbd197d1132a26342e399f3255e62d44cb97031e2e40acc0a97ed1022204c84257d1932a5c0c4c697d1132e21accf789070b8e67cc9d18f97211a5c54274895d0ca64f2cbed962f11e6519482557a3932e21acb8199ef33e6265cb8197a331664232bcdd2132e1e5e6a78fd2131322265cb818f1f2e4264d4a9e896510da5154bc389051ffe5eacd058659119a62ac82f99af07f23f9acd7c9971292496cb818965326a484ccd7999f2cba4584bd097e928a26072a2ac99713223c7cb9099352a7a69eca2a898eb26b484c4c9966107924d9ccd799352a6a263c1fc83fb2f0e617491a8f9120be571ca279381304554f6b9081cf34f2484ab90d7031e3e2644957899724262634b90925b2a0e54f40e886cb0d9a66949b399af131e4e7c24c84a13462265c4a4970312ca21ac3bb93753362644cb2e97e9274568c6d188e5b1cf15c8618d921313223c7cb908993131a60b49b385c70e6e64d485681cf131a5c0c2d78971131e617c909899308d2265c85599430782668c8d7917d0746597cc11956b331e448cb108fe327da2054d0490889cf33e5489c8e79245960b6b908f1f1322484c4c99367335e64d4c1650ada55e073c78f899124265c844c99367131e617ccd7842d326a11a44c685c7132e5c0c26190ad22f65e8c26c8ff72032597c96780332be639ec1018205035e448ca815721932e21acb90831b132226342e38997215645f4bce582d931e617c909842d039e42acca199a3305a137c8d783a32cbe4b3c01991491cfa4f5c0f581e524f15c86b909212af3b15acbce4f1f9e3e26541d2921323325c644c9519993224abc4cb89952332130c0e79455131e65a4a204f1fa4265c844ca51999f8e3fda957d2af132a466478f8fc7242639a478f898d0b8e2642957cf1f255e3f1ccdf52af9e3e26342e389909e3f264438e8f1f13321af49574f1fae063c7caec8f1531a25c0c4ca9521242613fcb72831b279d576678f899524265c0caec83ef2a425ec4ab88f151326484caec90d9131e3c7c4ca970327e241bc8a59781132d55c60a59570af635c0c78a8993131a217490995d921b2263c78f89952f621a249f593c8abb357644cb579d922a5c0cbce898d323a67ccbbf885d274658bccfb9096abb3484caec97031e3e265478a899326ea24144ab963b09fe1c743bb97b1131a5e1c77992b521824d048a4932d2fe24004860880b06365c9a779c79d1de55ec678a8993120a5c0cbd8947cabb33c7c4ca8f1513265c0c9ba886b120a255cb1d859f242613fc38e898f2bb2190447b971d0db6414ca7393ab2c625d84bfd86f5323a4bbc7a7824d1f264b9c0e798af1f3a5e8404a9910b23b5c0c4c6885d32393c7e9098f152e06458478f97031e2a264c909830f09fe0e94b2c9161131a1ddcb1d8905256a5ec638e8f1513265c0cbd8879b1de53c564c889971e2a26542cf9703242656d427f871d21524d844ab97a72f3249bc9d4844734f23c3a9d4d7031e2a26549378833242656d427f90a92f4e167c38e898f2bb24ea4c83925d299549be90995b509fe3c5485497a70e3a2654937923b20ba2634d4090612b6a3c544ca926f242613fc85497a70e3a41744c69a8131c6484cada84ff1e2a42a4bd3871d132a49bc7e6873d20ba263491d844710d6255cb8197290b3e190447b9795320e4f04b179141114e67d41d7976ab1c70f247e6873d0e5e5e64435890712ae167cb8199ef31c63cb41d7885131b65e8491980c301820ca4192970f2e2a417cc1590bd0cb24a64800953ea0c34184cf25a81a42613fc1fc83fb2f0549be43589570e3a263c93791bb35015e9ebd385c7065226341e498169e2b484cb8c95b49e1f265478b8f0f1e2a5c0c4c6861124da3d7482558b3ae06484ca059161316643048155783a4265e0cc80970f2f1d67ceb81898d0b8e67caa32c98d0e765c0c7ae856328ca3e1482b5781ae065764bc053a9931a2654b8185c72751641eb81832920961534c8358e3932a255cada97031f2e416cb17876306525c9abb8c98f2e064234a98869b0eea5dc2846d08d2e056476b818f15323956d64cc95b52e062664a908990ab6b2654a1089910e3a1af4ada5061ae1e4182d00c2513401657e4c8995f31c60c6ccaf58e3863e638c18389949e23598c4c65401a8023c42cafc991075a657cb9e898d0e7665ec7e39304b2bf657c4c8961713265e9483889910e7665ec72f85d126415e964c683ad2e75657ecaf89912f4a59d4caf97a509fe3b2c82e898caceb266435e967523ee2632b3ac9912cea3b2a9bbd29b1e515e961d689912c2e3f1c1ca84ff1332638cc8d87e928222634b31907113253c46a1f8d1d1e21657ecaf9363131a41747e39304b2bf26544c9995f13220ecc4cb90a92a9e) (ReplayFast.packedGroup 6 0x4094d3d8931132e5a144c788f71f815a168129213075a69ec4c996852e46264435e81d10076617c18d944d0782580c24b84fb0192670ab91c9910d961b3481297232f51670ecc399c3224e0ad4b498ec3224a112cd395685a04a484c4c9899134f61af4b4283ad22f25f54ca15179b4f6265c8129213126245e4cb88fc0a2f369ec81292131326264435e81d12d0a0eb489382e705c244e40fe84973285449e83c91271262249c15a91790571449e4cb89910d961b344988927204a23d4893946ead6b13dcb5a5a7ba04a264490983ad34f60c6cb9d91f713195a164c896851322581cd3d91a8ad0b5a143669a7b35295a1681299ed13224094b039213132661544c690372d0a1cec964540fa81e3e42a59d0012965482e4c9920f199632d487d96fb287e47645f98ed1306e616c90594bca9c7538c94a5025932269ec4cb886d204a5c944c7916d131a443439d939525921c84b6997df09fe4452b69c993122a15acb6986910cd2198c8cd510dae4a2644812898f26ce264c4cb9a7b11ee5edc886516da2da5f7ab69c98d216e5b4cc1f5725ae4a5f7c27f96f1075a00ec22382b531e65f7cb78823f00760eb422382b509fe51c4d369725131a265c81299df1fe2252492d886d132240149968993333e119cd2e976f2a3e23344678e89238259744cb886d2fbe00ec11f90251292677c27f8ff1039e547c4c8925b2fae241c8028165075a5c944c684e911564f5c821809311b65544c4f866d24b15976b2e85650f3a41a2c79c90731e626344c8873b2fbe69ec27f9a5d0ad63ca488a929ab1e744544c956f1afbe13fc88a89931dc6265ab92d7df09fe0eb4b924ff1afbe0fe41fd84a91fe161de4c6873b122a21b44b298772de14cee4c6873b1e514096bef8995061e13fc81283f907f64ceac05d80b31e6448c483845331f6086410f969f06e6554acc3c1cf05ce0b84ce153fba7f6263abb8c99710da46ec3669770b38b265c4a49753338a661ac5bc965122662da8b6c4ff22dd426e84d8998b2e708fc09d997322da59c2b2ac6cb23ed670e89c823f3386595277ed77d34da111c01d82712ab6459c7c88e7502725d9277fceff1dfa53aaceed07933b9450e4cc86bd226a265411f81d12efa111c1d6803b20023ce415a91432caa5d24049917d132e04e49bc8f991f225dccb07537993321af40e897490272265c89a83c1047e1b3484d93791f3e495c9e18f9127b613a4a34947f05823a0ac81c4ff226a640ac75c169017e51a2a38c44528e146b630c80deace707440e78f7ca2ab08048aa813920da59cc7c88eb32c31456611f816522b246b2ca2d94531d54fee11f816527f604eca9253fbb4da4feabefc4ff1e3d5516aa2961b932611a48ea550791ee541a738ce711cea037a81fc995207e67e2ca2c46932893ba64ca84c703fa3ba494a54e39d86538aaa9c9a32aa60bdcb0d4fd192862662cabd957131955ee4cc925724a6074427489671cb562d695798b49f9f243c47357dbafb6413c2248fceb45768ac4cc5197a1f6301c5f99197269e3984abd5a2b92ce68aa74bc1371d2e3f42abfc7350d8e5612b0bd617255d3cae6d58f2a9cff0c1ca2652f7ad1a23d447b997125ed663ecc78e7f2afd55ee810957ab0db0c1cc3650d9a97e4df2a83c98f047e541a90ec98f02ca5542a83d68d32e24e0a88dc0b92d594b3e4c78447007649f2aa8c98f047e00ec22394f12aa24b3a97bc98f056a40f409d94f125ee0802cccc087048a13240fe5617ac2e264278fc991255e265cb8192131e3e6664d3d911b061e0c9419384a3095a2654a8386cb0d9a4874ccc89912e06265c88d830f132a541c3658f1f24264364bef898f2872264a90ed8b5243a263cac389071322265c909871f2212500c964898d339a3f5c8e8511bb33226449098f1f07de4abc4cb9703223662d40e7845f32ce51144ca917d24b663d4bff962f33e60f24bc197a11f3e57bc14498d305465fa4933562fa426666488d8f1f255e659c1f781cf288a45f44ca925b31ea5ffcb8189972c5e62d422f896510d65fb41e497832f4257bc144945105466074933864d30a15fb6b8192af132e58bc4ca98b5242626444c697ed3326605480f875f1f2e236c7ad58f593225c0c4cb8995131e46ec88498f51d9e5a244c6511bb3322644d3d8f1f132e484c86c898f223650e44c999672fbe2652cccd21333323c7e9098991255e265cb818f1f316a5e8c4b29a7b120e430ccf991bb22c26a044ca925b12925f1c19283272f3660acc5597f10cb24004d1c96b328fe1dd4404882d31a6603cbcb854b0ab25e3496857c7a426264478f90c333e645846838b1f264a4abc5f9934f185e69a4d3394272bee265cbd1886d120e43ecac38c0727e65becb059703132a482ca8386cb0d9a636465a97c71e9a62d48dd9a811a8e617c1e494291f422594b5399ef239a69ec0e7920f177236ac89997a1072651441d180c11e621c7c3818ba71e4e696c7db8ed134025f0c7cf8d972b36634cae195ed2fd215649a8976d1996616c3478f610cb256dca1996951b82438c850936d2f7a2cd40788f1b33713cc61c9899133e65e84b818997242645844ca95070d9a1b2c4a4925b23766a04d3d81cf12ca21b4b5399ef2b0e241c9648f311e5a1cbc39e8fb734023e7cc69854b0ab23d2c2fa93d51f5a189c46d959f325a)))) (q (q (ReplayFast.packedGroup 6 0x5f7e4cb97df1d8d56f610c95bcaccf263c11f81650076111cb334f1f9f32657c48a8f1f132a62c4bef830f0986265cc1d99f91e063934a86898f1f7213fcaf94f03861e5f7c7818f0527b653f443591eab1633c0c78298b133d93ee67818f0522963ee2a94d95f03961cec96491092c0e54a44c7961d043a683ac58c9911e3e26541d295a9060e24542b28f990ba662c4bd7873b216e196434892c933d2581c4ca8307074a657c043973b226a5df44cb952b1ebe19a43908663353649c4939900134515df64c7803b088e5df477e827101be4f6c9e19529237d67a6b818997316a442442e960333d25e144c793bf2dbe13e4b35976f03a24e6c10780f109ce61da78fcf031e0a3c7cc8184ff219e47aac81cf1f32063e8ca0883ad35422644aa8d49108765542d50cf031e0a6a8278fc99132063e8c2b28f991e063c142e9873b1e3e67b4d3d916f075a3d1486091f91fe6524477c5411ae0650443bb95dd32253be64c781672aa165ce043997313313bee77d8ef91dfd392e7258e51207d60decaf9836a417657c9055a0fb2be683a8acd159131d42368468996a873265ca1c8998b43f13fcd0f8998acab2644b2a8998ac330c4cb0c5165a2ca5f7ac05d80b22094cce99995caafbf5f7c9094f1f9e3e45947838f031e0a536478f85650e76415c48a85d332063c5c7cc98ff20be3c7c0e7968d0cd64dfc74e9a12a0bf417c8fc8ecb21824ceac7fcf051e06452c0e798ff1f9d640e48a8f031e0a640c792914b132262c445893b09e4b26447929903282224542b28f071e063c142e994530e7662c49ea9a0720ae22c445688b31e5e3e5c757844732365afa757c3ad282200f427485651f320acc75782b52002430442e933f0fb24adc16188452e963fcc96481cb1d2e581c33395489e4b3c944c8873b2c4607447e45623b20650444c889152c461cecd0390391e4a4b24b0398b10cb213a49d78fa1320613a448a9623282240948318991316219649d78f250e764b24b0391352d6e0eb42b28f990f664efcb078f91132e57c4827933b24525cec4c7921b2aa13e867d09903204a265caf894111e4a264439d92c92c0e5adc1d68f99209e5d4c7f997c5304d3e869148f972d96263c7d092cf34da4caa827d753209e41e4aa45025a2ca5046b8192132fbe418ac81c9911e063c14c8194111f324092c81d14b219e4ec2812d7df06364094c81591b8cca263aa08d41134f6159439d90570ba6265caf8952b33060c7cc8d92c9304e19a4ce28998b04f1cec2e9982734f63c147838f0333da4b24b038d47132e0eb4a2991350aca24548c998b11f32263c01d84472efa69b4cef82b526ee4304cea91f92dbe13f427c976f03a2263c4cb95f12f961964caf939b2dba263c6cb8cb51772657c5f993291f96398499b8cc9267a347461795f72e5643ec6038b3326724fccb7d943f290a3c84ae189972be20cdc68391cf23b257b46929a3f17722ccc5d395cf131e657c87d8c2f17e6301c99c93f32df6265ca958cb51daa3b94b8494611da21334ba6900f27764b544578ead347a4ae2d1fcd312e9656dc7599a3f27755b760ff99291f426772d1ed079259d4dde48a9376a8233c147838f0333da69ec1d69827216e2454c5886590aca1cec82b94530ba6657c1e089972be254accc1831f282260f4c8d9785347a5b7cc7784f903a25b747af898f0076111c79c9a6d33be0ad4c9d992905ca0b0cba5988b1d5a4b3c83c971325723e247f558279d8e265aa59d55b29660ae2b0cd0010fee5862d33da67304d53e618d831f29f22642cafd95f255d4c969578bf3163e4c949a75165a04a4592b6ed0371331524681b8998b0ef61dc4cc557faafe2662ceed9dd133162dec5b8998b1f7259c4cc50d9a1b2266280ed0252039690ed218998a97352e44cc4ebd9d7a26628edd1db1331534ea698998adaf5b5c4cc5107a20e2662877d0ef13316376c6e8998ad3b5a744cc59edb3da2662d09d025342568a6d148998b417682c4cc5aa1b3da2662cdad9b51331542ea858998a16f42dc4cc5993b326266282cd05913315edebdb8998a887510c4cc54fba04a53ea984d30913315eaebd58998acd759ac4cc558fab1e2662868d0d1133159deb3b8998ad4b5a944cc55f3a04a57caa5fd4bf1331528ea518998a94352844cc52cba04a4b2a848d0911331543e3f78998ad6f29744cc580b910a2662879c6cd13314bd681292f4aa5721b44cc52bb90e62662962c6cb133145964cc84ff0636478405f99029efb266436687eb1ef940de8129a7b132e40dc8b2831f253e44244c65037932e5ae481b892909d24094a4486cb0d9a07444cb9a7b258a3e7c95d875f2a5622b44549109075a264c1e09135131a54b405c9a7101364d7487984f90876602cb5b91391f2a543c7c852c5a06e24a427481d1204a265c47b8949291221f4d3d92c52f6e264c9b3890735420f0479183ad31f6409443e8997129240dc49492c5120e6a8479188f7292262c4b6e88ad2ca163ee4c6952d017269c404d935d09f263ecc059138a06f265c81295ff063e69ec1d6973b131a1c7c81b5627ae7e42544c6873b2c4d5356c5d879b0d9a5352be2cff32e7569eeb818ec7132d4096812899134f624c436686cb2f8a5c8a748c0831d22037ab91da7b1262409490983ad13265c8cb42803705ce0ad4b4692c0ad0b) (q (ReplayFast.packedGroup 6 0x51dcd21899731ca5ae44c79213075a5a34cb882b52412577c75a985f047e541c09d8139039e12fc0f98e71017e396c97a8f95270213ec17e83011cea56f2738c23f075a39c472d8f94b25364a496582fd060239dc73a84d909a656f6ade89a29d6b484cb0b823f2a0e04ec09c83ad32e2073c75a93db33fa3e54c9484911d2167f6909823f33fa39c403e94c89cb7073c26f8e5aa583690ca3b961724264b044358996a583488c960968d132e5ae4cb8898f075a617c15a9209330e0b9c17282e3097e4e5cc625305a8b2283c9825a43a426690c86c81d113225754b9e9aa126ca5a42aeada4321b2074475495d5132267ac90989972be24df47be831f253e2634ad798bb1fbd690e75492131322524411f898ea1b357544c899eb21b22644d21995f17e6484c65a93712baa3aa4a48898f0076241cb358ba728ee483cd3893831dea265c83c813b2be23b1c82c8f7d1a3a47ac6658d4730aa4cf41d6986f272244d41e08b33056a3fcc7c89021232e0b9c81e8e8704e230bcc0484e71a0e3ef47955a71932e3aa44c89a43120e52444c7966b2baa67ac909995f34e261bca3b803b075a482415a82e732520cdc6838d471772483c87d8bf3196a4dc45d38c072be23b1c7be98bb19964cf4c2a8b332672465cae793f32e5659dca1f8d97290a5dd4a0095c32bda406c6179836a1b3264cd50879b21365cf44cb8ea924264364c369071253e2632b9ed2131d5252444c7803b120e59ac9c1899720f2416486c5a71932226344cb98559d52690c9099491131e00ec483966b28ee4d8c1d6831f30da4824bb9921330aa484c1d680b903a2026c4cc86bd34e25cf48438319132a5b0c81b99c1132e263cb4699711d2a08fc15a90072d5a0b9c80999532276140c77582510a013cf679e8f3b248951de754947729122642a3bc9910e6a51dc4c9921330aa263484a85d31f9a581c32b89070ac61a649b281d12d523e6478494f90782433c96092212d1a19a44c79943007661bcd298f9125023acc9065095a8ee264c90983ad13221cd484a8fc71f9a3c2c7868f931f3e484ca3b8993075a241c881909527b653e4a2e81cf25825a3432b960732865ae44cb5943875a650c27d96b530aa26344c7937f007604e474e8161056a49f4a7d910f0386525a84ad095141e580a786cf0d30e13c26a3b899324260eb405e83272c053c2ea3b8993242661544c886c51e163c24b09898ca8ef51dc4cb550d9a0e484c1d9898f132e54347a68e8b1d2a09c49ed4e8bb1ca265a7a6d213076600ec043823f0986073c4cb8f4d1d164bdcc72521fa7b6487c8d6987a9e9b021c1d980deab67263c09d95b2a1c334244ca90e11e993ef66038fbc9d533aa44cb58df93260b9cc6f4ea99d52263c47b98e49d53265c75488f531c93aa675499731326484c4cb89952a9e1e743cd99bf33262632cb9c3c124263aa4cb98991132a265c95d8e4f0076021c1d9823f2842037c05f9067220e68ac8fc963324262654754803b32be021c1d9823f2842037c05f99f1237265cc72794d7131a67644cb92bb07223bb47778ef1220e545c4ca9079027252cc7c8903d04e265049475517aa2e5d24bb2903d21263af4b3790feac67393c9099973132a265c75489910076657c04383b3047e508406f80bf20ce441c8dc94d733e24aecb199079027252cc7c8903d05c60b9c7cf8271043a3d0c15999fb02f649d47eb8f2322a958ce90983b3007667644cb995f047e021ca8b963304025d942648219261652bc7a198cf25213c8e7e39213223a426c4718f2331de17949f65067876600eccec995f047e419c8205421932a508406592129e870ecc01d99d932be08fc8a98f432012556c89c9999292d419e8338139065652bcbb2596ba92e131ccb54e4fa42665cc8dc8e4f1c9a657c11f8995010e0ecc01d8311017a6764d268ee9243e037c7428ecd078e40f47ca955b024a3d0e2258f42b2e746e4909823f132a00eca6b81d1131a264439d9584a9af021c1d980b933b2535a8dccea92426657c11f89952372265c4c892bb22b665cc18f9975131a56bc98251b99d5267c44c9813b242608fc4cb92bb2a2e46e2754d95f132a130c909823f010e073c754921332be2654261823f2fd64304909995f1c962654261808707663d24aaa90550616538a860d0c1061e3a32860d95f242626544cb823f010e0ecc4c992f731c93d264c6921332be543411f8087076600ec4c8830f27b646b42e38f492182487acf8d21332be2654cf8950d1c96130c11f8087076600ec18793db252a037c0e78ea92c6641340bc955ab3e3484c4ca899133e2171ccdf898cb3e326549098997257666fc4c699f132be04e4909899503965d24043823f132e4aec1d9898d2972264c97b98e4b3e352e4cf889931cc65082cf8d213132a657c11f899733e2657c11f8995010e0ecc01d8e471c9a02f418881cd25ca481c06f92eb1d8a456c86094152ba567c61d9803b20823e447628271056667ec0bc8ebd132665d4a57898d33e25d92cdfc0b9337d67c60e891f69d8b26541398ec533e159de61796faa0db41b47ca96772af53aae4ca83b3063e585c0438ee91d56586caa28f9520da5d542648e5b28ce586483c84e50242510cb335549931e08fc09c9548b48b233cd225555807608fc4ca8e4b010e0ecca869554a8af1934466886b28ad) (ReplayFast.packedGroup 6 0x5becb0a984326664bf4a139a672bee47fcad894852b36502c27c84fd343e561412692c5242613f427c92a9131a013c2349a7b132a4abcac2824d03a23a24c7c997f32d54b160e892c523763e8c6a3910b1f2a5704af690731f8a3efc69295b6a8172644d3d8995255226341e49213255e502c964898f088e5e1c7e990d72c4a4104ccd8e9f02725d92adbd5b725a54b264c8871f25913f8e4cb8fe3119623348e692a9131a264c1e49213166a4abc5f9952b2e06418c58f8c2f263269ec4ca83a5132e3f8c465922f131e56a4bdc5319a6322ee49e6966108d2637cba397632b1e4aa44c6804f242611a44c89a7b132a2cd49578bf3163e1c7c9648fc72816687c1268c0729fe40d4c7c8ba4ab1f2e9cac79034a633264461792a9166a4abc5f989972a565c0c58f93192cfa52ac7684fe39326484c9548b35131a4abc5f989972a565c0c8318b1f2a623f8c3b78775328a2ee46179a372cfa3dfcc548fa321f640f4bb19015303e57a4b365a37ae061dbc7f1899324264aa44c689972a5668dab3ecc2f13224aa459a92af17e6265c58f93192cfa3b445d396a520fa1cd48785a37ac2a47341709a3720295216a429774acab606487d96faad5f2414b5752a9a55207444c885c72e06418c4cb965526ca424492a52a9a552484c884898f132269ec4ca83a5255e515c4c984470e76171c4cb952b2e06418cac2969d33de43cc96498d92c0e67848959a0f2a52456cb2b8fa322fa4234afe830733e63e6498d949f04e210dc8fa52a9a42644244c7899134f626541d294571326111c39d85c7255e265ca95970320c65ffc9d695852d3a074487992c931b2581ccf0912b341e456cb2b97651f4645f483c92a92bfa0c1c2b1931b27da67cc2f094a111b64112a2bd70313221cec2e39063132e2454a2b8f97341645a4d2c85ab2a561ddc8779a832e06418c4cb891528ae3e5cd0591691322652ca95908d2f561ddc45c856b316e1cec2e396a10a963c7c96486812f2e1f6c9515a83a1223e4cd4195109f2f26447cb97e92e06264439d85c71f2e184cd2c85ab33e644244c792132ffe652c48a856b10ba1ddcd3d8995253a67ccb819063132e2454a2b9a7b132a484c83287e11e6e6604019989931e23e4a94ed29d2f1e26442e39654af1f3e4cc4c81692f1d62667cf914f1f213e5eb819063132e2454a2b899132961cec7cb9899316a4e8c3d390651eea637478f909b2b094e8ec4c97030eee418c48a89972a562644ca593a3118a194ca6a972eb1336264b819063132e2454a2b899132963e5c7d3921322124e7c4c781650e76171c96496072b663e54d3d909f13296266b819063132e2454a2b899132963e5c909873b0b8e1ddca9592c90e4a1c642b5885d316e626494e91b50fae3dd44d28fd111b65d9aa78d165131e08fc01d921b29e2450ac35d16530d53df68b28f7ca0c745948315551a2ca5542a48d165292169ee8b29a7aa613459498454d5a2ca53544cc52c5a2ca4b14bb88998a0db459483650d1a2ca4342abdd1652af567768b299dcacab4594b2a58b7a2ca62dac7dd16531f5500e8b2940313314b4e8b292d2a55345949545255a2ca4952763d1651d8d5fe68b297f8b5074594d4154d3a2ca534a9f9d16510fa2662a55d165295557f68b295fcb2a34594ca88998adaf4594b6b50efa2ca43bac6ed16531b95a768b2969cb3934594ce48998b4534594d145a0ba2ca682acdad16533694df68b2937cb37b4594cde550ba2ca542aac8d16510e62662b98d1652e61602e8b2980aa23b459488e5983a2ca660a82cd16520b15ede8b297b69ef345947bc57aba2ca5eaa7b6d1651ed958368b2960cad4b4594b5254bfa2ca52faa51d165294552868b294a0abff4594aff517fa2ca45fa848d1652121426e8b2909aaa1f4594a87507da2ca41f2879d16521e557768b295dc9fa345947e8552ba2ca54aa95dd165257557c68b295f0a4c345949305253a2ca494a875d165258946de8b291b6b033606459a92af17e643ac8b28b352b22301a875d0eb27e560668b292af17e62c7cc0c9165293655844cb8b4b295226345a486232746484c9578bf32a565c0c831958f27e64ce4810994513222e9ca9896d728716066c0c93f3180e55fc4c85439a2ca2634bc392132ffe50e483a558fa2ca301c4c8907d3121526e8b292af17e62c7ca4d92fd174e4fcc60389910e3e563aa54d2af17e62c7ca54949b22122e9ac2dd85b35095dd6bba90e0a74f194c9d38e6f2dd1694e4c7868f34a605949405381931e4e048ac559bab364af44ca5165a2ca657a878d4dd21e13a669c88e98b0d757c47be52c193263e441439264b2bf657c4cb92c130d626349099a431326264439d90712a9e1e6c8a596631f9a3f2479d85e521e9553eaa78992b487690c9099459132e21ac98292c1177251dcc358b3326725ecc99890fb180e2fcc9f9964d266a265cb5c8ba72b9e59dcb059213131e00ecd21950d241e44cc4358d971d52332c8ff95b11a8e488c1d6985f09f630bc65a943f31ca4764bba968d2b36570c15a95ed330e0b8c80e84bf2e12482a982d86b131a15ac9609a4324264c144c8873b33d641c480891eb0f663cf2c35da4324260eb4c3552c1a582264c90495c9132d4826d2194772c2e073c909899731ca5ae4b469971131e0eb415a92092bbe08fcc2f8eb53252))) (q (ReplayFast.packedGroup 6 0x5b2c06f898d2e2e3b647538e909f9326447e495ff202266f49818f10a1d7264495490eb274e404421d91e0a43f4aa47638991075a0c1cc10898d0e76487cc87890f132e5b5ca01521fa5523b1c4c883ad060e60844c6873b0ad6021c4c79549132e08fc2e3803b243e09c486893d89d8f264c954995f1d8e265486e993f1cfe4f6c21b9a18a1bb4aa4caf899121ba4424aa44ec79322265cc358ec731b23e74954899713220f04a48898f30d6523ccaf90dd0e764344c6c90eb2d3a6284c368f71224644d421998eb25813b1e954899713223b1ca48898f32be69b41d68447307a4aa44cb89912922263c11f803b075a523ccaf99df2be2241c95d90dd08765544944977b1f4641accee583d9cfe60f4b1394f12899523ecaf92a9291e263c4c89367132a421c73f993f017e44d421b8fc734324e94ccd81e11fae671a7e3d2a9291e263c4c89367132a39fcc9f80bf1f8e421c4cb952b08d244d48f984373432459c7c893a51f3a04dc8fb90f331224aa44ca83a92b520c1c043954523aa45f483691651d55523ecaf92a9291e26544cb99df2be226449b38165047e54ac9fd8449322a4aa49be89972a56523c4ca8ec72c2e677caf88449085649ac7619a44a7f74aa49fd92a926fa13e497193910782585ca47899513224d9c4cb907d2be20594234831f1fe659cc09c93b3028a4e0495481b5006a059411f93b3085655729c0c42b270249ec140818f032264ec16f53fba6fa13e44cb948f132a2644c358ec725c60f049b3961727f6059423490dd047e455c9c082812e963e0ccc7927b25024c2483c803d20b2521c8de537da552265ca478995132261ac9b3961727f660f49be90eb31b1585e95480932c2e0f049c8948f132a265c4c88ec72a564b8c806936733be57c40b2823f2fba55ecba4831f307a04e4b8984f9088e3a64143974b296206dccb892809d874aa414083c127224ecc7f98e992e963b0cb6d548fa552265c1d49391047e00eca4781d10396459c82082713452657c0b284472b225d6c88e926109d24edcba08edea91f4aa4b0b8087291e5594caf92a92c2e08fc8a992b307524e4481e82e305ca4034ba489a302724104bc25565a55200ec9c8823f2aca264488490dcaacb657c0b29565311e55249cf91dd2082503a806d00d2551643e879990eafbb0744bee9166a1bb657c4cb92a9131a43747eb95dd255202e4c9f92c92dae52faaeec98f017264fcaee91b70e3a42a495855dda552263405c95dd327e2654af890dd047e677ca3581cb02ce04e4a498fb701ba4c0ca699584a9274aa4a49898d13920f24a96914d04023e54101828122e60d7418f837b28fd51ae954898d28d63fcc9b152b1a56252fe2e68995297e60baac2d2a9131a43747eb952d336e4b24ac290eb305d66de95483ad0172263c944823f336e00ec09d96ad1f29577695490dd1fae561487595dd2552263405c993eabbb2654aee982f2da24b242f885eb3392263ac17d2a9132a57c42ed85dd305d4376954898d01724374c9f8994a1bb4aa44cb95f1131a02e486e83c92a5a657ca95809b1ff6655c91597c51df6035c06d80d501b23e749ae973f260613e4b0698c124a63df4bb9914d03a23e541088281043e5a7ca4c8edd2846678abe2d2a9131a02e404d97c501b648aa76ec99308a63b7283ec99120fa63ec9f9917ea10f4aa41d48307304226348438fc7294562464829402a5532644954898d31225f7cb8197a1301607449f19a7b3122484c8b892a9131a26541d281d11f3e5f7c1e4931b32f25ffc0a4898f0e3e5b448f253e3a7c662d2bd0d891242645c4954898d34f626541d297a1132e54acb8190632ff26734bef99b503a243ac84d94dd33c64eb49099a7b132a4aa44c69891229e5f7c7cc95f909f2536c8b883a502964afc2238ec52ede4ee4c9c9864a57f265c4c7871f25921a1495f53adb16a4eb498d97ff0292263c38f96d123c966d6954898d078a484c8b892a9131a69ec4ca83a52f42265ca95970320c666d48a797df32f20e6c91d95370186581c4c795f9088e5ffc91a9669275a09c4c5a9293273e55e2c48d07d31216736ce6907d0e6a5612ce6da7b132a484cbef8993275a4aa44c69171074a4c6c954898d24265f7cce69637227269ec4ca917113260f249d6845f1c9205240e5993924ca3a84c435171b4f60c1c4ca5939a552263420d99389d434aa44c680ed01d63a82befd7032fbe2654183970322e25f7c4ca8777132e65444c88f6d21e60744954898d2a560e94a85865921de484ccc1950f2122678c9b48fd70d0e1c0c33f98b5257e678476299b8a6d35c0c8b897df0eee265c8318995132243bc7b690f33306543ccf190910ad2537490983a526d254aca988fcd25925e5c4c78855088e5abacc1d70322e21ddc4cb89911eda418ca95953133062234bdb4f6dae06418c4cb952b22e21ddca9890ef1eda5cc4446879d2db145c64cb952b2e06418c8b8899121d63f8a8b8d11d22e23f8e6658fe3185e5954c218993241e4c949578bf3163e6064d349a67284e57dc8ff9485132269ec68493332b62566c6a395ed1f7e265ca95970320c65fe46d592d331b2616ac0cc99134f634246178fe3255226344c983c9241e332c6d59213166a60649578bf3132e54acb819063264a2c7cca293cd2cc211a402798df218e54c4ba388cb119e) (q (ReplayFast.packedGroup 2 0x487c4ca9491131e00ec223823f2a923b8c7bc986b122a0eb4875914b1f920744a9580b927b626347cf856b1f26694c78f8659243a68548b291dab42b68540c79280aa57264476392a9075a487c4ca9491131e08fc223803b21d63f240e88ee3056a3de4a9595f123c213e421d95512fb64a047d180832236) (ReplayFast.packedGroup 1 0xcaf89971d8e2644954921f132a0eb4a488ee3131e111c01d82b52a923f5c39d9541131a39acc10921b336d55269548ec71322)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880040000000000840020000000000000100880240004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880040000000000840020000000000000100880240004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880040000000000840020000000000000100880240004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 74, 77, 87, 91, 100, 157, 170, 175, 218, 231, 235, 250] 0x4000880040000000000840020000000000000100880240004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
