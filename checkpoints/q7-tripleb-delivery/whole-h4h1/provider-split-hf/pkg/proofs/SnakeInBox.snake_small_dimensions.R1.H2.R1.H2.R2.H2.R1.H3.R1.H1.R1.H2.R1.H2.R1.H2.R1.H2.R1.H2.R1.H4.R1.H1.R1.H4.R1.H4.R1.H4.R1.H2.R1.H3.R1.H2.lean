import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be3646b857)) (.fork (leaf 0xc217c2d857) (leaf 0x10de14426))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xbe16c2b853)) (.fork (leaf 0x1aa2d44e895) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023c4768d1)) (.fork (leaf 0x1021c437851) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xdc5b1360)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca38c52865)) (.fork (leaf 0x1ce1bc33863) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xbf57723a)) (leaf 0x348390560a814a28842024))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x79072)) (.fork (leaf 0x102a03) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf55e3258)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x10e1dd)) (.fork (leaf 0xe619c31843) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c728e3)) (leaf 0x1be2fc5089f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23dc738b7)) (.fork (leaf 0xf21d432855) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x109151) (leaf 0xe6dc638a)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0xe21b43584d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xce595242)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x102dfe260)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 4 3 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021842e821) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762744d893) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x146685286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12789e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xe21a432829) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc6d8623e)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xba1340e80d)) (.fork (leaf 0x18628c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfcdf23e2)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1d639c728e3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1398c2))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb6565234)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x110a1f)) (.fork (leaf 0xee1cc2b837) (leaf 0x1478de))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xeddd4254)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xe21bc3382f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xd5da4246)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xee1cc1b833)) (.fork (leaf 0x14224447889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x108e0a264)) (leaf 0x3a43c86d0d61a834c61052))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 25 3 (by decide))⟩,(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe17c2b84f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023c440871)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1e61dc39863) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdf5b736c)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1da39452865)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc357f23c)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x12620c09803)) (.fork (leaf 0x2022043f861) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12e8ac)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ca1b432863) (leaf 0x138840))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xb255d2b8)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ea1d432835) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe9dcc252)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d632c5586b)) (.fork (leaf 0xe21b42682d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xd1d9c336)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x7e0dc17827)) (.fork (leaf 0x19e2bc4780f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x105603262)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b23544c859)) (.fork (leaf 0xe61ac32863) (leaf 0x13683c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23d4728d5)) (.fork (leaf 0xf21d439835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe45c124e)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c72869)) (.fork (leaf 0x1d61bc35863) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xca58d240)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xea1541a815)) (.fork (leaf 0x13623445883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xffdf825e)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ce1a433863) (leaf 0x124e42274))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xba56d236)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x85)) (.fork (leaf 0x1021e434859) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf15db256)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd95ab248)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde19c27847)) (.fork (leaf 0x16a2644a893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10ae0e41a)) (leaf 0x1ea3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae34c63857)) (.fork (leaf 0xfe17c2d857) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x20238440861)) (.fork (leaf 0x16e27c4c897) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e638c59873)) (.fork (leaf 0xf61d439863) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xdd5b3364)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239462865)) (.fork (leaf 0x1ce19c31827) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x109147) (leaf 0xc157b2f4)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1021fc3b86f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xf7de825a)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xda1a432863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc738e3)) (leaf 0x17e27c4b88f))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xfa1d432835) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe7dc838e)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de3ac658ab)) (.fork (leaf 0xfa1b43582d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x122894)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x7a0d416825)) (.fork (leaf 0x19e27c4788b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x103e00260)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c23646a859)) (.fork (leaf 0xd619c32863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1422744d895) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1d21e434865) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc8589310)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xde13c1780f)) (.fork (leaf 0x15226444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xfedf625e)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d6394718c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb8569236)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x106a0b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12b826)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x141852))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x124898)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xba15426845)) (.fork (leaf 0x1a224446889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x109e0c416)) (leaf 0x1ea3746a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b22844c889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e61ec39833) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe05b9370)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee39c63867)) (.fork (leaf 0xd219c32829) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc4d82302)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1322240c809)) (.fork (leaf 0x14622c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfbdf025c)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ca1d436865) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb4561234)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x112a23)) (.fork (leaf 0xfe1dc39857) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12a824)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1da1b43284d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x123896)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1622b41882d)) (.fork (leaf 0x10d18f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x106e06262)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 1 2 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xe619431823) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee39c6b8c7)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xea1cc32855) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe5dc4250)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1d61ec35863) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x121812)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xee15c1b817)) (.fork (leaf 0x15a2744888d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1308b0)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0x125e44486))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xbd5732e4)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5702e)) (.fork (leaf 0xfa1ec3585b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12c8a8)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de3ac678af)) (.fork (leaf 0x10616f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xdb5af24a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee3646b857)) (.fork (leaf 0xc217c2b81f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf61cc2d853)) (.fork (leaf 0x16e2644b893) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xdcdb2362)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3a472865)) (.fork (leaf 0xce18c23827) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xc05792f0)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x610a212422843084)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12d82a)) (leaf 0x10f1cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0x1378be))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc728e3)) (leaf 0x1be2844f81f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xf21d42a835) (leaf 0x14c691520))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe75c738c)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3ac658ab)) (.fork (leaf 0xda1ac3284d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xcf597242)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1422741081d)) (.fork (leaf 0x10f18d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1035ff260)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 4 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 20 0 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 15 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021842c821) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762744d81b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x144858))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21a432849) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc758730c)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xda1341680d)) (.fork (leaf 0x15224444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12f8ae)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ce394718c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11b806)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023f4768dd)) (.fork (leaf 0xee19c2b837) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xee5d53a8)) (leaf 0x38c358670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x10e1ed)) (.fork (leaf 0xde1ac3384f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd65a5348)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1722dc1c837)) (.fork (leaf 0x14224446889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x10960b414)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 17 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1be17c2b84f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023f44087d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1e61ec39863) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdfdb836e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf21a433865) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc3d802fe)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x18620c21803)) (.fork (leaf 0x2022043c871) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfb5ef25c)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x10d1df)) (.fork (leaf 0x1ca19431845) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb355f2bc)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee39c6b877)) (.fork (leaf 0xf21dc39837) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xeadce252)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfa1b43282d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xd2d9e33a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x620bc1682b)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x105e04406)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 0 7 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c23746689d)) (.fork (leaf 0xd619431823) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1be35c678c7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfa1d439855) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x128820)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23a473869)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcb58f240)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xbe15c0f817)) (.fork (leaf 0x1962ac45883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d639c718a3)) (.fork (leaf 0xde1a433847) (leaf 0x125643484))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbc5712e0)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x87)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf25dd256)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde14427847) (leaf 0x12581a)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xa213c2684b)) (.fork (leaf 0x16a2744a893) (leaf 0x1528f4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10c611266)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be35c63857)) (.fork (leaf 0xfe17c2d84f) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xda1ac32863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf61dc39863) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdedb624c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ce1bc33847) (leaf 0x13c848))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11e88c)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xf8dea25a)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xd219431825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb155b2b4)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xea1942a835) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1298a2)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d638c658ab)) (.fork (leaf 0xe21b43284d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xd159b244)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x15a29416825)) (.fork (leaf 0x15e27c4780f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x131832)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f23646a899)) (.fork (leaf 0xce19431843) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xf21d439865) (leaf 0x148689510))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe3dc024e)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1d21a432829) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x120890)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xba1540e815)) (.fork (leaf 0x1922a444809) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xff5f725e)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13a844))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb956b236)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1021e43b839) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf05d9256)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e23bc738cf)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd85a9248)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xea1942a845)) (.fork (leaf 0x16625c49883) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10a60d418)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x10aa13) (leaf 0x13583a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be33c4f88f)) (.fork (leaf 0x13e2744d893) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1e61cc31833) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe0dba372)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21a433829) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11f88e)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x19222424809)) (.fork (leaf 0x14624c41803) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfc5f13e0)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x202384688a1)) (.fork (leaf 0x1ca1d432845) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb5563234)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xee1cc33857) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xecdd2254)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1da1b42682d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd4da2246)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x720dc1a833)) (.fork (leaf 0x11218f) (leaf 0x150870))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x10760740c)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 1 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3746689d)) (.fork (leaf 0xd619c31843) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ea1d439865) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xe65c5388)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d239c64869)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcd593242)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xba16c0e81b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1025fd260)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e63ac718c3)) (.fork (leaf 0xee1bc33863) (leaf 0x126e46274))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11d80a)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x6704e)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xf45e1258)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x114a27)) (.fork (leaf 0x1021c43786d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xdbdb035e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xb215c2a853)) (.fork (leaf 0x1aa2744c895) (leaf 0x1538f6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3646b897)) (.fork (leaf 0xc217c2d84f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xee1cc2b853)) (.fork (leaf 0x1aa2744a815) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021c437831) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xdcdb224a)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xee19c31827) (leaf 0x128649276))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xbfd782ee)) (leaf 0x1111a5))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2102202402803004)) (.fork (leaf 0x1021f42e83d) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xf5de4258)) (leaf 0x394368670cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xe619c31823) (leaf 0x13783e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da3ac728e3)) (leaf 0x17e2844f81f))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xf21d432835) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe75c7250)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x10e1e9)) (.fork (leaf 0xfa1b435865) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa213425845) (leaf 0xced96242)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x10e18d) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x102dfe3fa)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 17 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 19 7 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b235c64859)) (.fork (leaf 0x1021842c851) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762744d88b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe25bd24e)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1d21c434865) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc758723e)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x13a2340e80d)) (.fork (leaf 0x13224444809) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12f82e)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e639c728e3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12163b272))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb6d66234)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023f47a8dd)) (.fork (leaf 0xfe1dc2b837) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee5d5254)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xe21bc2782f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xd5da4346)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1722d41c835)) (.fork (leaf 0x1a224447889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x10960b264)) (leaf 0x1111d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 25 4 (by decide))⟩,(bitC h 40 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xbe15c2781f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023e440879)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61cc31833) (leaf 0x144681286))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdfdb824c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21a433865) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc357f2fc)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x14620c11803)) (.fork (leaf 0x2022043e879) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfadee25c)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0xca18c22825) (leaf 0x1388c0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb2d5e2ba)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xf21dc39857) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xea5cd252)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfa1b43284d) (leaf 0x140850))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd259d338)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xde19c17827)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x105e04262)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c23746a89d)) (.fork (leaf 0xd619431843) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xfa1d439865) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe45c1380)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1d61ec3786b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xcad8e240)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15623c45883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xffdf83ee)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d639c718c3)) (.fork (leaf 0xee1bc34867) (leaf 0x125643274))) (.fork (.fork (leaf 0xae12423843) (leaf 0xbbd702de)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7)) (.fork (leaf 0x1021e434839) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf1ddc256)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1de3ac738af)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd9dac248)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xee19c2b847)) (.fork (leaf 0x1aa2644a893) (leaf 0x152874))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1338b6)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee35c69857)) (.fork (leaf 0xbe16c2b81f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd219c32863)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e634c59873)) (.fork (leaf 0x1e61ec3a873) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x12681c)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11e80c)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1021fc3785f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xf85e925a)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be35c6789f)) (.fork (leaf 0xd219431845) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb0d5a2b2)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfa1d42a835) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x129822)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de3ac5586b)) (.fork (leaf 0xda1ac2682d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xd0d9a244)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xda19416825)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x103e003fe)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b235464859)) (.fork (leaf 0xe619c32863) (leaf 0x114e22442))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x148689288))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe35bf37c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1d21a432849) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x120810)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7a0d40e815)) (.fork (leaf 0x19226444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xfedf63ea)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d6394718a3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12363f272))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb8d6a236)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1021e43b869) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12b8a6)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1e23bc758cf)) (.fork (leaf 0xde1ac2782f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd7da8248)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xda19426845)) (.fork (leaf 0x1a228448889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10a60d264)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe17c2781f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1e61cc31853) (leaf 0x145683504))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe0dba24c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1d21a433865) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11f80e)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x15222414809)) (.fork (leaf 0x18622c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfbdf03de)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2023846e8a1)) (.fork (leaf 0xea19422825) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb4d62234)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023e47b8e9)) (.fork (leaf 0xfe1dc39837) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12a8a4)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1b42682d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xd45a1246)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1622bc1882f)) (.fork (leaf 0x11018f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x107607262)) (leaf 0x1e635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xe61ac33863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1a233c668cb)) (leaf 0x17e2844f897))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xea1cc32835) (leaf 0x1458da))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe65c5250)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23a473869)) (.fork (leaf 0x1d61ec3584b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x121892)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x4207c0e81b)) (.fork (leaf 0x19a2744888d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x101dfc260)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ce1a433847) (leaf 0x126645274))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xbdd742e6)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x5d03a)) (.fork (leaf 0xfe1ec3985b) (leaf 0x149862))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf3de0258)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x10a16f) (leaf 0x142854))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdbdb024a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1a233c2884f)) (.fork (leaf 0x16a2744c895) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10d613266)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c4b857)) (.fork (leaf 0xbe16c2b84f) (leaf 0x134838))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b235c2c857)) (.fork (leaf 0x1ae2644b893) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e638c69873)) (.fork (leaf 0x1e61dc3a873) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xdd5b324a)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ce19c31847) (leaf 0x12964b276))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xc0d7a2f2)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2402803004003004)) (.fork (leaf 0x1021fc3d86f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf75e725a)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c237c6789f)) (.fork (leaf 0x105163) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac738e3)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xfa1d432855) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe7dc8250)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3ac5586b)) (.fork (leaf 0xda1ac3282d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x122814)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x14227c1081f)) (.fork (leaf 0x19e27c4888f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1035ff3fc)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 4 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c23646a899)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x114621440))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17627c4d893) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf21a432829) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc7d8830e)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19224444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xfe5f525e)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12263d272))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb7d68236)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xeedd63aa)) (leaf 0x1111c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1121ed)) (.fork (leaf 0xde1ac3382f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x124818)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x20230440841)) (.fork (leaf 0x16224446889) (leaf 0x151872))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x109e0c264)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 17 7 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023fc4087f)) (.fork (leaf 0x1422644b889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf61cc29833) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe05b924c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ee3bc73867)) (.fork (leaf 0xd219c32849) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc4581300)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x12222408809)) (.fork (leaf 0x12622c41803) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfb5ef3dc)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1141df)) (.fork (leaf 0x1ca1a432845) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x11a804)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c5b877)) (.fork (leaf 0xf21dc2b837) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xeb5cf252)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e23b4758cd)) (.fork (leaf 0xda1942682d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xda17426845) (leaf 0x123816)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xde1ac1782b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x106605262)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3546689d)) (.fork (leaf 0xe619431843) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de39c678c7)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xfa1d439835) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1288a0)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcbd9031e)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x13e25c0f817)) (.fork (leaf 0x19a2744688b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x130830)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d639c71863)) (.fork (leaf 0xde1a433827) (leaf 0x125e44274))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbcd722e2)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x4f01e)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12c828)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12589a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xba16c2684b)) (.fork (leaf 0x1aa2744a893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x10ce12266)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xbe16c2781f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xea1cc32863)) (.fork (leaf 0x16e27c4b893) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e61ec3b873) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdf5b724c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da39462865)) (.fork (leaf 0x1ce19c23827) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc2d7e23c)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x11620c05803)) (.fork (leaf 0x2022043f879) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xf95eb25a)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ca1a432863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb1d5c2b6)) (leaf 0x17e27c4781f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ea1d432855) (leaf 0x14685c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe95cb252)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d638c5586b)) (.fork (leaf 0xe21b43282d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd1d9c244)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xea1941a825)) (.fork (leaf 0x19e27c4780f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1318b2)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 5 3 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f23646a859)) (.fork (leaf 0xce19431823) (leaf 0x115623444))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xf21d439855) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc9d8c240)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x13a2540e815)) (.fork (leaf 0x11e23445883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xff5f73ec)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e6394718a3)) (.fork (leaf 0xde1a433863) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xb9d6c236)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x5)) (.fork (leaf 0x1021e43a869) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf0dda256)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xde19c2782f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd8daa248)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xbe15c27847)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10ae0e264)) (leaf 0x1ea35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021842f851) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ba3544e895)) (.fork (leaf 0x17627c4e89b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12781e)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xe21a432849) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc658523e)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x18624c41803) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfcdf225c)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ca1d432825) (leaf 0x139842))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb5d64234)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x10ea1b)) (.fork (leaf 0xee1cc33837) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xed5d3254)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xe21bc3582f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xd55a3246)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xea1cc1a833)) (.fork (leaf 0x12223c46889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1328b4)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0xd619c31823) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x14227c4781f))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23dc738d7)) (.fork (leaf 0xea1cc2a835) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x102151) (leaf 0xe6dc6250)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d239c54869)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xcdd94242)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x19a2744680d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1025fd3f8)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e63ac718a3)) (.fork (leaf 0xde19c31847) (leaf 0x13b846))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11d88a)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x6a054)) (.fork (leaf 0xf61cc3585b) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xf4de2258)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021c437869) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xdc5b124a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xea1cc2a853)) (.fork (leaf 0x1aa2d44c895) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28dc451458f9bba0a346ef458b9b5a36bc45e88bf049d162667b8d0c8b0f35b41458d6e8ae337fc2b845838a76148a2c0c35b07b515d63ae81f5114115ce275831089ff13fc704457189fe381a2b7c8ab115226322b6c943127a26322b5c52913be147a2b4c9430e5e25b22a0c61d0bdd141e0e585248a0725e427584cc893736b424d8dae8a03072c29544ff9c060a3c70244fd940a0f8a27dc6d90dae08fa27bc7df09ed13e636a86d3047d0f2643883c889ef1f7411f41a5834a25e210ecc07043a3022278c31513e20c42276c28f0ae913862918980854f0a9c15082368567118c23580b3092e0912155c2b30555137e09d820c899b067c4bc44c390f221ec11f44bb903612ea1b2c36506ce08da25dc81f049d0aae1558236896f15840538202896b158428f44b18fa21f5411f44af86c60d8411b448b86360c8412244879c4a38d21a4c34918d512161a48c6889070d24633447f8692319223ec34918c50a5e14b8b8288ef0a5c5c04475852e2dfa239c29716f911c614b8b7a853b0a745ba446f853a2dca22fc29d16e1117614e8b6e888f0a745b642c385862d5a222c2c316a910fe1618b52887b0b0c5a8442585862d3a211c00b168d108619a8af0883f0cd4577441d866a2bb220cc33515d5105e14f8ace858f0b1c55f4405858e2af2165c2cb15610cf61658aae85372a8419e829b15250fc619e8a8e87d725d42eb43e792ea17521e8c9710b810f264a383818ec2226a1bec9770152104c07b436f86ba08da1b4c283061903ee07d8976869731fc64082848693317c0018c6081fb066c4bc402f92ee03dc01780fc868323cc4bc8054867321f443f823e80af0b9c02b82ee85af2b1c56482c58c0625fa161cb4b04aa2d3214ecb6916d60526344814912f10a665ac89cd16b50a5e5bb828116f10a56312897a85272cdc59a89c5161503a658f80e71641002e0058b31163e2c840cc800b060a0cd459880e915c22bc4581800b066a0a7c59880e916662c5c58c8b0b15fe2bbc1a08ade83332bd44e18af681d32c8458f8ad7136e2b62005c34901d20cd4579830515ca0b5c56a82c7158a066414a829705320a74149800b1c6638c452a400b8016298a149c29314e10a761618a7a85330a74544429785322a6214ac295155106661628ab681d30cd4182829f058e0b2c5838b0915ea2bdc5788ae115c62b5c56c8ad1157e2ac4074829b052e2a445498a8d1502066453f40e995422a6c54e80e906710d2619a8305053e2c6c58e8b0b067e2c0c5788ae306832b3c56389af15910cfe5858af5137e2bda19ec33d14fa094453f433d852e2a0219cc64712ed0cd6573827915d10c1614f82d715a50a7e1828335053e0a6c14b8aa3154a2a745488a93151a2a040bf8a7e866b0b2c5594305858e2b0216bc2d705960b1455a42d7858e2b0a165caab04b22ab2163cab904a62aea162c295053e2a9a14ac299052a2a5a14cc29d05322a1a14ec2c3053a29e2161c2c3058a38c47178a52858b002c53042c3852629ba14fc29505362a5214ac299052a2a1214cc29d053229da14ec29d053e38bc7168a50853f002c52f429d852629b214dc295052e2a0a14ac299052a29d214cc299053638b47158a4e8537002c52e4299852629aa14bc29514e60a5c14c8e291c4e292a14cc00b14b10a5e1498a66852b0a5414b8e2b1c52293214bc00b14b50a56534829392e62992005c96f14ad00260048a1700150a460048a1500150a3e0048a1300150a360048a1100150a2e0048a0900150a2600489e700150a1e002899d000d0a06002899b000d09e60028999000d09660028997000d000e00089950005095600089930005094e000899100050946000898f0005093e4ba8971131109164b9896f130d08fe4b88975130908de4b78973130508ce4b4800a845f256c005421f8ed2001a10dc741000507f639d800283eb1ce400141e78e6e000a0f2c693000d078630b800683bf179c00341b98bca001a0dbc5e1000d06d62ef8006836716cc00141998b62000a0bfc5af000505be00385ad0009057600385ab0009056600385a90009055e00385a70009055600385a50009054600385a30009053e00185a1000104e6001859f00010496001859b000104862c48008823f161c004411d8b06002208dc573001104662b88008821f15b4004410b8ad60022083c5010011041627f800881ff109400440f588460022079c421001103c614e800481df0a6c00240ed85320012075c29500090386149800481a70a4400240c1851e001205fc259000102f612a80008177094c00040b9849e002205bc15d000902d60ac80048167055c00240b182aa0012057c151000902b60a78004811f04840004089823e0002042c11d000101e605f800480ef02f4002407381760012038c0b9000901be05b800480db02d4002406b81660012034c0b10009019e057800480cb02b4002406380f20002030c0730009017e038800480bb01bc002405780da0012024c06b000900e60348004805f0194002402d805e0002015c02d000100a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x10546b547b78b0e35e23dac7b5082a35a23dac5871aed1dee3bd84151ac91dee2c38d728d131a243bd834b19151dee3408c988d1319e465345e38bc61a241a58c888d131a0464b45e38cf23292242c4850bc60d2c64345e38d023252242c6791945120e241848506963212242c6811925120e33c8ca086930d2424186b9189d120e3418c5c88ff121423f86b9189911fe3418c5a88e7120c23986b9189511ce3418c5888bf11fc22f86b91891117e3418c5688bb101423a8691087b2d8422f44058cda2e2a1f8c3f108e6117421e8b5e87e319b45c442d78832196c16b833d880a0cf41f886888b8714ec2a885c284ab1dec20783da82db094c05185e2824709540b68141024519163ab86448f670d7c20586708f5b095421781290245190e12986428c3b094c30e86428bd3094c053807e8bab094c2f145cf8bd226022e0c13b0ba916b645488ab0b9e17022b4c6210b5915061298540801300242b4479f8c5e287c31a415f8502126409e81a9025e057a3b8c177139205e2293c9810a4e281429147358a4e260228fc51f130114a6294898085130a2439a474580061d12147c28f12b91616143877085230a442c2470d8e1a25ea3ccc7fb12fd1e463fb897e8d1705244ba868a84b7000c12d478b8ff225fa213c25502450a2e14584268f03094c03f476f84a200ca282c28102bd0a361468504833b06744bc407584b201d23b6c29112cd1dae48a89808ed300244b64767921a26023b2c91713011d8e48989808e83243c4c040f981f225da07bc0f712ed148629089808cb319644bb45ef84a617ba32ec65d12ed1a4e32989768caf195c4bb458d80121632348c43f0d262cfc1498b35166e2d043348b21164a2c3c348870395ea0a5457b46938e061a4c5908b1f0e821a4c58f8703018a1a445888af90832196c16b8743880a0cf434483f11516268c546474196162c3c0cc8690818b2bd40628af68e7f25ec516870c8e7b26044a486d10c0d1cee06680cb046d1ce638986010c611cde4bc816d028203f2398c979027606a40d2472d92ee091c02780f68d7b2edc35e8bb88e5710d411b4715904e20b44c6470f861a0c4413a805f04891a263448a9e8d271a4c594453d8a7a37e2385c53d1bed1c0e3498b2a85af0b5c565465b8cb62b6a380c03f00c20ba2260c2150426091413484c105dd1bf6054824704051bee0f789cf03e51bd66e988f51ba91bbe09880b703e11bb6669832319a91bae60386fd18111b4e69288211a4d1b2e017824481c30b9c07082e88d7331141268c428d67305460b8c0718122fec355c9e517e51a7666987c719a919ce17789a105d5068e0d189788ce30f844fb83da8c73207440c898c8c5309a424b84668b87244c3e9897e8ad713ac0b284be866b257c2e1424d92f60cd4126872d12f10cd63988976860b1854329429f8ad62602080c6af0d6208fa07dc97701f626d408040e38d3a1a8414b829d05962d9c16186730ce2002e005829f060a0cd45a38b3516922bd419f80e315ee2cdc3148ac881c72b3c57186ab15ee2bd459b8b3515ae2b64071863912ed1aae5788adf15de2c1458b80e9165919c633886a995fe108c1498b128ce7108c14986730d4b2c5c597800b16911a863368b8e8d3b2e845cf869d05330a645c8469d85961a6e5b1846f08ee1a663368b8c8597111434c8693165e0b2c3398b188d332d14349869596522c7c5908b43166e271c59a469385962c54589833f0d230b1c57d42cb858e19c458042c7883a1a3c348829b858e0b2c344829a8d230b5c566468f8cb62b72344c68f0d1225dc54e85cd15351a3e4bc8a9d00b62a6a344ca9b00b22a72341cc510512314a340cc8d050e323a33ccc9b0562327220acd5f082a35822d4cdc909ba372a29ec5a91bea14f46f945a98b52260233bce150522385a33ace1d0012387a339c67108432c14210865b060a2b82338c41f0cde0b5c20b466f8cb62b7a336cb850d6625ea335c979035a012c266465b95ae02ac56c4651966a2cdc33a866f049d193613c82448c8f000c154826304b5191645e88a48b3f0fdc2cf8630894736b42518dae8c871f642fb85ee8c5718ec3184625829202ac37882028c3725fc19d8a3d0ff50cee3f9897e86630cec19882448c2f02b4306c0a10489181e4c0890d147a24521b7c35906dd18161298065010601fa032c06500d207b2301c07900e207b2292c525130117fe4c0894710e224322f9c39101820e5a2f8c86910d608fa0f0c9770cae07842f6c663049d13061088213042e091419684c1131517ae0e381c9046d17a64938863122d179e1fa83f70c6517960b2812d035205ea260c4c1065e0bba2f1c1c900fd17863be877f047d177e263843308c5177624b8499048917664bf87f914661fea0f0c9770cae078432945d78fea25fa2eac213041502b61018209015a174610a82448b9f19c4339898c8b8322bc45588a9115a093c335866d131916d66d688b11b5d16ce4158831049d16c624c812f08d114062b08500844f301c1138c088b5f19dc33c898c8b5b17dc31645ab9bf6159c6fe45a99be637d4496897e8b4f25ec39386d10e19169634a897a8b4727440d045a190ea21cc11f459f8bfa25fa2cecbbd17a5086660382191811166e33286670ad9166650e865c8b2f1ff44bf45958ebe08fa2c9c979034a274c2664591913e) (ReplayFast.packedGroup 6 0x28b618e831f1315287e2458277062d285e046821503e528563768ce0942727f44fb8d8b197e32cc6638ce319ea342468e8d331a8e161c6c38d95141a36446c284151a8634bc68c8d0519e628463768cdc941b1bd46d389b710b21fa43dc8a0989fe1f9c503c57113e51fee46d88d281c716a43fd80e313ff06c45d140e38d22038a4fecd7b10ee35f22d4cb59026a2d6a16bc5a900860b5a4fbcd511076353a4f9ce13090d139627284be93e31af45c849ed826605d24f3c94910e2246210fc21f1145279614184070735278e33286671319277e4bb86610c1219722cbca1f0b2d275e4bb824f0b8e07824e6c9770cc2182432c4047806a011c3b7460f89ae04cc47e84630076258a2a0c60f0a81271e3b088a6907720ec4bf49c580761dba10fc21f113525ce6798d0b1a3a25ca4e1c55f0a55020604c8080937f02ac10149bd9b4e21644b789b79b6a36dc24d8d9d1b411d1e3a387448cef152414842c7858e0a4c33b49b599ba26ce6588cc683632edc0d88bb8935f34941db8d26935b091447c803d02ed268e2b282830722281c1ce49a19b2236824cec977015203da4cdc7f10fe926665ef8be6932f0a141cd4995826607aa4c9c53b0a55264643e89888b6734942d98d26931f04cc23449898e921d124c3c2bb056a08da249c495092525ce42088e51086351c424858712e51d5612784bb0eaa205a4c2cd1d1a6502060408780930731b41378c6e92fb014c01b497390a6361c4b789719b2a36946da496f90b61ee427f87e70fe215c43fa44938926262a37cc6f9049d25b65f38bfa92d717d42f746578cba288432b49698b76198c319496792ee198430586588ad7131c2b549658c2217ba38dc8370b7a180438d862c92c7098c11b49618dfa257c0a4889a92bf15940a386fc8b3f0fd4330859e8193031c064823691d723ac46a88d292bb081c4e8820892b723ac4acc8d711a508be117898c82ef05dc4e5817c8c5717dc315854092a308f43864945842604ec48445b98b5a244c2dc879e926f10bc2168236824f049c0a1842691eb0d7406388f4925f049c0b08426925b0ba44f582ec9243085448fc0a1040d246e2fe86610c61245e2b085670ecd245611b85eb0245244e45688af049d2446126870c921706b401f87709213082c4dc820c8b4725e42d184cc8e5710cc3954907848609244c54037806e03240b1876e920b07540e982369207098c480c237025210e40e988ff8282109a47ec4d7026605ce0b989d502e923e60d481ad048923de21c853b0a0123d605380870ba923b611e85a691cf00fc0d681788c4f08e409381748583189c2f742bf857e0b0411b475b8eb61d1210dc1fd0436226a472cd351a32238667d8d0491a336346cf477b9b0235543bd48cf9a5634fa445c88b1a3523366808d1a918f340468a48c399b233ba460c483198522e66568cc28d0732b466446798d0619e245bcc0d184122ce6068c26913321ec5fb489797c62fda44acbe317f921d643a8bd290d721ac5d74891972a2eba447c86b175122365ca8ba88fc71f843f18d2c8fc3222c3f08d169117222c3edc7db1a05222e44187cd8f9a33c2441c7cb0d731ae466d47cb89061a263448cc489070d2c3e5847d890611f463a434b869632ba3e5c88108bf117c3e58c38910322043e3c7c71845220643f87c58f8a303a43fc87b0f871f0c5fc487b90f61f063e08be490f721d43dec7bd17a921d6437866d8cda2efa437c86b08e311c45d5486b8cea10962128b968067003c006825100a20a9c01945db92c2176a42fc95f11c90b1e16387f88cef0b1c1f8cb2507e219dc59e4675858e111e2238675164d14f62c7853c90bb1f9429e47e98b1e1fa242dc7e50fd121666d58dba90af36a46dd48559b5636e2429cda91b7121466c48d9a909336246cc48439a961ed2420cd231a7120fe6908d38906b348c69b482f9a4234da416ccf71a1d20a66678ce4904f3344672482199a2339a40dc68119710d266168348903330bc1a44811980a3062407cc05183520265ed8bee8ffb2f745f840e381c62f2a3fdc0e317911fe65928446858f1fdc1638afc8fef2be458844879c1a121a3face0b090d1fce7068e108fe3382c70842cb85962eca348c2cb1761038e16580e31769117622e8b9885971fc434c847708de1a441658b648fe311745ce47ef88ba2e6a243ce0f090d13fe70084fe8a7b37c429e47e99bde14f2385cded0e151f9e6f5870a8b1f371c2c747e59b8a163a3ddcdc30f751ee66e087ba8f6f36fc3dc47b59aba1eda2c3cd5b0f6910566ac8587082a359a2c3c5871ae91f8e68987e199fe1f6e67687cd99ae1ae66608689869632aa340cc7d0d11178e63d85e2890b31dc242467998e6120a1a5c47d0cf21a04638834b19051a063408c908cf319e464f434998820d2223fcc3f08fd11ce61d84728d0730dc22f447d8f9611f43418c350d72311a341c68318a91f2e60f87c798161f165fa87c397c21f065e887bd977619b65d38471884a2e4a223cb3b07e1109633b866d08e2111c5ae8b39084919b63368b868cef2c8c33acaf916190b5e54682d68b532a2c16b4487890e16a433b8e1a8b5319d47114487890e16a433b8e188b5319d4710458f8b1e376c2d48dd08b1f163c6f247bb8f7637642d48dce8f77163c6f147b98f72375c2d48dcc8f73163c6f047b78f6e))) (q (ReplayFast.packedGroup 6 0x2aa46654971955e25c24c7c4c7131d2d0e3bb8779047d2cf611b8b3b814e0e4259cc4310afe0d6c4c94b33941e1492362c6c50d8e08fa115c48b045628b233ac675058e2cc65198b209473228451c88a2965b09a431489cf08d52c9e31986311432010c11e817490230fa440849f7876220ac4fb4b2392f61c4c39f433199a60cc466a4b1d88e6304461247c999a61f2466a4b1b810a080a58bca9d1b212c3618382ff05d511ce52884728cf3294433c447f94a211fa40cca5110310d2652883488f9729443e548c194a22302441ca5111052c262b280a1072927de4fb8244960f09cc12d49bd90e223c4469496f9b3a29746d289bd10b236444b78d8b0b6a36d2582c0cd009e1dba581c4af09c12bfe0a3849095ef0e6c035839095eb333450a4af38262126423449f39a0a347c4208a6110a6216c27f89f30ae21f9c3dc8db51b4a2a0c5578af19a662394577c6d31a21266660a86b30dd62662576c219182114de29b8290933729446ce8895182230942398cb1198e33746798d051a3234bc54e8a5d1b4a216444b88b70cf222e446188c71526364c6d08db70f7214f427f899b0ae21c2c3db8aeb9b6236cc2da8d8b11a12b6e6d68daf117e2b6a535c92714d52ba610981f095cf07c40f6823d058a18b2572c2170422262a4f3c4ef00aa0c32361c6c313cd2b8e1af876695c302a4205839094a330cc11e8c30859729441658adf93b62eb2165c2cb1789276e5db8bb9174a276c5d14add99d60d7c6744adb9b5a191c6d740ed84ea0e6c0768314817307ac05c81ec95b31a9c4bd4ad780aa103c1864ad5835e06ac4c545ef8bee17ba515ca2b11a500be4bb840b005d2b4e5c88ab917822f0c0d88ba311192b461fb878a959f253c3b4495792ae157444d4ac59a5e34c43698d11118d016e2a1846080b3016c02c8976958725dc39186650cb92b061a080fc90230fcc4c5480f947a2a52355c5fd0cc218ca119c811101e301c6048bff0d5508be119822e957f004400a836f04f6101c1c84abd92ee0dbc20585f30d95295652a8850890b2954424447388e61212348c691178929461658bc690a329444284a5d94a2365a340ca5d1a5635122f1c5e313061a0465d4abb8bc632da554c5e31969297652e8a5294af352452b44f591e613d44bc4a9582722a522bac14f10fa1784137874483eb07d43ae8575144e22924c4c13915511dce3b9898894df101c4c8c2a307c5243e3bb89908bf31b1c2fc82c0824f058409347cf9302249c431890e8f931f2419887cf13ed191e2568a6e84ff10b41ac827f0c8d2ae63f78890956f251c3b24ab58d921d02559c05306192ac609981e8955f351c52b4aad80a61dba555c7d313012aa609287d10ebe2a52553ca2d05dd2a9621b8439046d29865308848954732a46584aa190de21d42e6c59d13fd016e02d85cd12f12a7e6978a9d94a6350c52e4a9b803e005c2e8809d12b90436086866912ed28663188a190c651b3636786cd047d2a6659b8b35021a28cc4bb407380da01ca54bc9350ed92a562f8874d0e8927ee66989fb19a92a4e4678a5e95231e246544a8f8b6a3684501cd8b1b2101ce03981ec8e6b26042908a030e692a264bd871f0e221c3226cc77509b2234a0bec17d134a05ea360c6c10c2625aa1c0c8f107012a1e076824480df07ac03781f0950b2fec60849718f7229444b845d1842617424f7c9810abe072c2934313862627bc18841c3928e173a0e0c1c10386262a537c4ab048a22f4537470181c21c041224a8394a236524ddc0f7137603e2540c6d11296246253fc39713de0e5253ec2750489265e3af899694f702a41cb4a798e2618043164a778d9224ac48c4a758da2252448c4a739062244c538c25907620912537c259049d29b63af874494d7218c4a3891880bb017401c8178826b04d40bc41c5815203e20dfcbb7177206fc0e282448bdb19842f64a6981e2091224bc49714cf09a42304a6580e601b40f449c38a76270a4fbc281049d165e4bf85970f2126f637a89bc92e71bd44fb89fd19c633d466e897288bb16a45d28979172206c422e8a63975a2f024b7c6f512dd217637a885c94c327dc4214a5f93fa27dc3bd47b78dea1eda52ec9f708291fbe2d487ee8cf3260c33c44838b52260c16b8483199112164c184848bc7260c2f1481b9306206a348c5a90d21296e2d4845c90d70b5c2d4886a859716a416547cb8b52260c16b87ca91830b5c2d48983118122662d482d7113121fe2d482d710fd1f8616b89830b521f82441c2d70b52260c4418cee911f0b5c2d4888e910316a416b888090eb16a416b887490df16a416b886e8ceb16a416b8674858f16a416b82c690f716a416b887b17f9296607188088ffb038c3fe488b8b52260c16b888a90b71bd442d453d8dea14f23f4c6f50fd11eee37a87ba8f731bd43dc485193fa2142424c9fd1091295e4fb858694ab27dc3dacd4d0f69294e4fe8d8494a327f46c3483d8c42188c11f4427907a1db20a2c145084d01260ba804902f5293e12285dd04d21192526c2191829235646a88d91319292e12789130eae2282145ca2d0516262a520c8390ed926263ae8988947b1f5c3ec823e94770eac0758244946f01041d9c23911f90eae1d583b3131528d615482af046d141e4c085610a0d28ce59b8669166928c62b28147040928a64bd8a290b4d) (q (ReplayFast.packedGroup 6 0x122c63cc2750629154e628846081eb0bd41cd855301e9026e041809b0f01160e43b88710b0531de0bd81e9030e060c16282050b7e02a44f189768cef242c27984e302662eec33b823b0df2150c2ab821718ea118233bc133177613cc271817b0cee061c0c18217121131d64ae84a5094e183233bc6f9102219da639c27b04b503d607a898a971308f4358810109f6094c2fb864312a208dc5d58a190c762e222a9c55302320e6a38dc7130e3531c601d82d518ca0c5412982850e8a0402637c8610ff531b611a823b0df114c62a985310a491be615186f898d72bdc245494f90c2289c4a788a298d30a1418a4537847614da553c4d7026614ec151835b080e2a9c11d8c690df12a9e29d82a306b62a9c2a9811b0a3e1b0c0f84c698aa6129c25281190a3e09141cb86c300c92a9e4088537154d26964da8bdc85db0bbc4d282ec98cf2a944c948a391b223542b789411145319629d813309ae2a942314c63910219e2630c1191021317e43b886118bb135c5c24c5b8196029407b4c5989ba2e1262bc0bd0bd5315621c8aa518a728d45c34c51895612b4122404f826613d443b810109b2094c36785ef154a02ac02780f7049a061c4a8817a989f218447887fa989b341c68c8ac519f531264308c48989721cc3b94c418ea2236c6204b6f83a62dba2e2c5db0b891b0e49586c29893249c53a49bb815226ea499c93912662632623c23f188b18442fc48c19182310e3768be294ef21c44a38a76988319f44494c3f91722f8a61ec74914d930ee1fa82e6956b26044958ab4987312a44524c378672181a613c5e11815280634f897a8fc3309c50083de85af0b5c3f08d110da62a4a49ec9450c2d027604e82448ea724f43b247478ea61d1a61ac217042220445de44b586b612d2619c97b0d8a2c8a618c7510675184e36786129807289c6014c2f983a2d72508cba3142225e20dcc1b90c6130b60ca80f6815b17cc05649b5997e32a437689b4984f20ec1ee4189807627140c481788eb717843ad46138c2617ba508c88f14210f7e41d83de8eb71d34434875a98471d343ad4c218f76282260fcae50415306e2fb8611058130661128244982f26bc1228c159a4a0ec46934a6b8fa629aa508c59d13e21f8a426ccbf1966331c5084769909a1da2601c15702ba300a4e6c9cd13ad29c66928d27135e29c42d94c0f8bee1502606c7510bad302e3a6875d0e8930162b385610b9d2e063a685d6901f1b5c36c85e109f61d744074a1d847a1c5c5c0415982ba05642f6865d143a2732510ca210cb9083604e820c9807244c45285910eae1a141274b5f90222d7a5ffc95307012fe60998a5e97171e7c0218a1994362e2c31845bf943218cc2df817485f70bec1f24bf58fa61d7c4874045806a01125f8c8c117c52fbe69283ad1a4d2f9645a88bb131927864f0823e97a32f444bd46e587560e5a371c6e50dc6226a550cd9d1b422baa3f3c7e70ae114b629685331315297e2a8892708c51c6e300871b175605d24f9c5ab13e525be2d5896e933716ac56e899a8fc72db43818aa085af2b743818b6d14a2297c4c182d70b521f8c69f4a0d8b5628324b9cadd0b5625ca509c5ab15ba284a5f1cadd1185120e5b6870314a2120a416cadd1059162656e858890d71c0c43547cb8e062db43e548c18e062db446048998e062db444c487f8e062db443f47e195ba2db43818a510fc1223e381888e91031c0c5b6888090eb1c0c5b68874858f1c0c163459d96da167243dcb6d0e0621ea52ccb6d14b1038e5b680e317b72f6c5f8488b95ba2db43818a5111152f862d584fe8ae316ac2b84bdd95ba33ca5eccb6d17b12f5e5b68bd697ab2b7467a4bd189d62f3e3538978979b154429d8740977f118c3e7835b0a012ef6177805701de17425ddc235035605ea5c9cbab17260bba5d5c8370b7e18b254ac5e115292e9e099853b08d92e363898739171a1e7a5cbc9770e4e17b42ccc5990cb127862d0868711351dbe3b088a4808b01143b74529930214a44f08520972b0f1c1734b9390762d6a401c8030bdd1be64088aa68def1bdc37c4b8f813a03e25c6c043171720ec1734033807603340194b89960a25da5c3c03b16092e16099853b08c52e0e5b5835b0816074c39d83da92cf25dc30f884b12ce275a441cb6d15ba1c0c3e588c316ea220a504c5ab0fd228225c0c12d02fa02d40f84b7f875209125bec8b308e52dee438873c96f326044948ab496ef135c0ba40b781e202dc122405f80ee017c5434411882216325bac9fb197d1ff65b68bd90ff91ace60086b2943718c450d863496e70ac414a83db08162dc630f89768d5b1ab40b3897896df04a447f4b6d979a07345e74a4d97e62ffc5264b6b93020d6c2b0851e966723d4552451f93022ccc28f49cf88d6273c2334b69822603e237dc5d10df52c5e6978b1696a30fd45a842fb85f60bba59cc56116712d8e205897696c32a0c6d24b5f80860b9a5aec8b70cf12d6e021862c937302bc05b890887330e644dc839a923f158448f4a8597be08645f38a8496b314ec0f849f9826627e250bc4310a76263a4fcc239142d0f861f189f907c12d5e47c8b55825e05e25a9c40f01860f7a5a8c40f01860f8a5a7c5610df9048e0958122969b13ac15c830c90df1c0c4bb8b1f146621ba5a5c5d1041919d633a870296932fa45fd8aec968f) (ReplayFast.packedGroup 6 0x101c2c0879718921b0c5c284610a3a2a9c5dd80b900c600aa3cbc4d70266101c1ad851f053e07340e8802b18aa2a944bb803b0e4e25440ba43c58396080202dc59d17d100d6651897b09ea00d44c088710e7a2ad402d88370d5a1abc3588133078a1dd462584d912b6234c08084fb107a237c2fb85ef122e1d043038bcd0c1302ac48e8608878b13d44bd803500b6026c6c58b9114b60b2c5ec8b0b0cea2b4c5eb8bed130221c439e8a4d17e62ad45428c2b08fe08645ef8ca303621a9c5d2888d0b3a225c459847315761ff411988190bc6379c69d8d9d1a2236f465f8ccb104228545ea882d183a22dc33c884d17ba342c6428d1d1b5a0f12304c9430f3a2c9c316859b047a25dc63b817b048e27740c182028a132e4452d82cb0ffa2f64585867515a62f5c5f68233130221c439e8a4d10322fcc55a8a85185611fc2f1821917be06c43538ba5111a167444b88b308e62aec65f8ccb104228545ea882d013604cc6c586af1bce36746888dbd0ace245c3b286d90aa22d0c60e88d3116e137433c8461109a2f746858c851a3a0f166d78841117e12b45308a71142633ea04dc9810d621f3c637877709f5016e27a897b006a026c099850909ae328c3568bbb1216101c08384d70266047c27182ff060e0bb41e2805b10210f16082811f05fe0c2417683c51022129c6464509820e135c4c088710e7a159c48b87650db21b5c2a889230bc2118435388d302021d74452889b117e22d434588e310be1a32083c98110e21f3c36c8c2681372c2c33a803512f6047c6518d3b130221c455a873d09c604cc26b840713520a8c63d8c890ba2011c5c88a5b05961ff45ec8ad317ae2fb41198a4d10322fcc5428c2b08fe178c3768cbf105232a45548ccb19c22f54416821917be379c0d88d111b7a1a9c3568ba5111a167444b88b308e626d45ee8d0b1a3a21044728aaf14aa026c0e687cf183a362c45b8a830cf2041c5064201880e26a41518c7b09ae32242e8895d013602840c885c10489041e45c86091b21026e09984d71776101c4d482a318f632242e884e318f225740be80a10476091437c813b094e1412023c5570ace245c3b281cd0aa231b40f84035823e328c4bd84f506b615dc08381cb0ac2160c356809b0eea312c26c8c6f02022e1412985410a1204cc5528bbb08c2041401a83d3079e10040238ae518ea262a01ac4f506b615840e58583189604042a086af107a1ab408285f704a615841ad89a9061200d457b839b015603c42f788f90e0a2eac3b8409b983a328c083897b06b6072c2b0858309ea15dc08f8d3b080e26a427181330a7607d404d80ff9722296c16587fd17b22c2c33a8ad317ae2fb4119834903620d6c0e585610d4e2e94446859d17d21acc614847f0bc62fcc5a48c2508e62aec65f8ccb104228545ea882d0a76101c35886af0d5a086441b8d9d1b7a0ac43bb8b4301da20f412985f7006a02ac05080a90bde23e44bb8c870e0a13ec4b488b71756246c6f484e10cf21dc42c5884d08a22f7464c4035880e15840e5835b12ba1bc41cb8abf15ca06b419480ff00ea00d448041ff96de08da0fac6b10d5e1ab43538541168608fc63788d30e921d1426e8285132e11841c88af701e207fc10088f90349026e356813309ae2eec48582a309c626a4203853b0aee0d6c08f84f50ff6234c08c84610f2e144c07a8c7105e21dc41e581a90312026a08cc7fb11a613742314107994625ec08c81f509ae14ec09985610396317c2bb835b023e1ab44858ca512ba041c37846f3954a058c3794ca58d621ab426b8561015602a405389770c3e1bcc2938463101e17bc61346f389ae10e45528a35031200941e582e6820f0f3c1e1840105da041c57246f192ba17cc2e846e590220bb20fac1190ac2317c2bb835b023e328c4bd84f50a8207d42a08c2683eb04cc29d84d708c2041426b81330d5a1abc080890b177617843ae874503ea12a425684ab1316091420080a10dc9150631085f70d9e15042f789770de61bc45708243850a226a08cc561039615dc08f8ca3080e26a427182a318f231ec12184070546328c4d48c7b0ac2072c63c84e318be15dc1ad811f12f604cc29d84d7194a322427085d1023206440c68163041e029c55241198546135c64485d10266101c2b0835b0ee22eec01d86f9154a029c1cb83ab0232329c12242438266135c64485d112ba0284122813b128a141412184a70df1329e09d8504984f1abc6138100994b145452f8a74994725ec5e74ca18b3a225a015c089154a261c0158580993f349469389af13ed2dee5bd8980993b1a1445f85908c132f8c6268a9c82b318240ac4c9b8f6e1c2e385857098cf15846334c999b16321264bccb3198d266e557899a93ef20c44fb465d8156197264accdd17ba3412649c84d17b930364938c0c992315840e58977192204ec5a74c9192ee091c0548617041203e44858211042e044426d898a98f3061c63c4c7b84ea0c6c18a4c79935206b40c181a918f6083c050848b18f20912640ca831bd23202647c03b02e932166888d0b190918361cd839704ea183204dcc650a7611846468275013609123c0c0830f0132361cd8af714d1322e13d8390991300fc19082ea990f2c2c4bb8b1f14662262642cd1d10822394641ca61155e214c5418c819b4a31fe6da8c7d8f72282263dc2150ba2)))) (q (q (ReplayFast.packedGroup 6 0x1fec33c464d9b5a36bc2c584ad095619324b7caa516dd245e4dd89768dcb029c51a4221980e30241108c18844f05845b74225848e03da10ec2a3043a089c11286e482bb05bc0ab815d1495243e6d28a0d10b236446c585b518fd08966038c09044a088424549018eba0402471ca5d1b4921f614a861f16c619c21f5c05907d5217e25484ec8ff7328445b446788ce283c230471b995232fc367c6ed187d06e60dc862c8cef25e45d281b110fd013e5c88979174a06c4027462b998e0472013c02704ab25ec12a460987322bdc5bf42558d4e09522f8c8f902ed160e2f888d283df102c0f745819a4a349c1d683b5131515060208b768a6f0a0412244f990fa13e460783388a571fec62c88d28a1330a423f45018d7e1c4c3864363876e27da196c57707e614da181c13316b10a7e0208c3a84ab13bc4bc420197822f5a07ac0f505cd07d61b78b3c832b29c4549419386c62cea0c4c4d7174d047666e8bdc804f009c083c97b0d4e28dc4bc40ff848e0df207ac2f305c9026e0e585610b0501761968ae4809f22342ce4035839e074411b402b9a4a349c60b83b5075a0702013cb9114b60b2c5ec87fd09ea2c2c33a8ad317ae2fb41198d3b12f6328c0d8802b106e04cc04d803506b61584013887710e20a7a013c56112f6328c015835b026613d407a87751896011c46984dd170a10dc21c802708161cec02e80ff18961abc356883d009d01760e5824701522d3c056818d032a0172013c97b005603d402384f50eea234c26e8b85189600d429d835b026620dc4bb861f020e141c35686b1020213ec1298aa5004e05d411e862b12a1041e651897b12ee187c01a802b01ea011c27a877511a613745c28439086e04cc29d8c4b0ac20d6c0e585070d5a1ac40808b8902f613ec2a0861d030e060c4df409b9302379c438809b0d4e1cf455a8ba50d5a1abc3588bf3149a2f7c542888d04322064615859d08fe225c2f188b308e62aec083898110e21ac448b8509189613ea083c1070eea312c4de84d90202256c41e84fb11be17dc3a08607179a17bc304410797e606c4585867517221a9c5d2888d0b3a225c10c8d3b1b7a32fc6658821142a2f544168cfb020e30ba08ccc1d116d041e6c58a1517aa34246888d1d108229846ce884d14262f746928d27135e32144188ada80bb017408140ff820e040207ac561006a00ac29d835b026613d407a82010a56073c0e88119130e0954639873a81eb00d429d835b0a02101c2b0835b087203d41818987167503d64bd8ca3006a00ac21c843712ee187c27a8561032613cc27189a9080e14ec1ad81330b0203d44bd8ca3006a00ac2038581183a0d6c1f28561135213d427984e30a7604cc69d81cb03ea1ab407f84d5023a062207ac8d309ba11840e585070d5a2eec0c4823b171203d4634890e8403101c1ad843708721cec1ed8303130e07be0528390832714ec1ad8501080e31bc158858106b62dcc3bb853b026610dc21c84510396141c3568b8903130a540ba871b03d600940318aa4820f1b3c60740b7847a286a023c775189d00ae01a8ca312f600ac4c088710e7a04cc26b80b7008e041c12380a90312063440786fc83131f2c26b813311ce0804054840b15c219c437880cd039a17ac5e680bd177d041e4bd8ca300562c2c33a8d3b0266135c05b8d8b19522e4452d82cb17b22b4c5eb8bed130221c439e8a4d156a2fcc5428c2b08fe2aa43fe82331032206c5ef82191bce00d46de8977163e07bc519847319622bd46668bd5104220b40c981071b7a2c2c69d8ca3006a32a40158de712f62604438873d17e62ad45ef82190cea02dc6c58b1f12ee28cc5698bd7150a07bc2398cb11722296c1658bd917da2934615847f15522bd45ea87fd0466206440d8ccd104220b40c984d7179a073433b4107820e0d741ac885f038e17ac51a818890bf36f45858ca917e608646c58b1f12ee28cc6588af517aa2e4452d82cb0ffa2f6433a8ad317ae2fb41198a4d1032206c6668821105a064c42f4107961619d44bd8ca3005604cc26b80b708c204146de80351bce2604438873d156a2f7c5698bd717ce362c0d88b9110de16745f98a8503de11cc6548a5b05962f645f68a4d185611fc5548cb1199a2bd45ea87fd0466206440d8821105a041c5dd885f0392071c51a840709e60c2417d8c610731217e26b8676901f277410247cb838e1e5e0a086fc84030d74629836e8313062401d8b94832706c46888b91032630745d2848311061f2c66f8bdd1a16313468e8a9d108223945308aaf12dd07de6288dae820f32a4658821917e634ec6ce8d11197e26d43768cc717ba33ec4b98d0b1b5a36bc68e8c1d117e12b442088e514e229844cd4047930221c455a81210ace1d942a884e30546011c61a8460816f2604438873d0f9e041c60281cd09e60802015c03506b614ec47b8501086e0f1429d835b006a140428388f70ac2072c0158ca312f625dc30f879709ae04cc62486c311da11840f888fd0dde01bc0fb803f048a02dc06983948f2f1e5c62f880f04a6309a407c61f09ae317c5528a3504a200ec40782e711fa20ec11e89510c56309a3cbc797032206340b184b718cd1e5e26b81cb0ced0f16205873b0ce107be60e8c24817307b44e481ee805700d415184070b020a5465184f309c625ec2b083c50546135c644853b0266) (q (ReplayFast.packedGroup 6 0x46e4388c5f1301041635386ad02021cc460d8b590489026604c80271302251c4bd85cf09ae2ad409987650aa211840828ca30c0e1b640e684f509e60a8c61a8183047607c207ac2af03fd026607a897b0c3e25dc3108099052a009c3b08ca309ea0cd4469811b09ba1ab462e890b026614ec62a846103a20d9c04b82470146314451c81e7114a0524183455586b60f1219ac027013225ec07a86210bc2041c65182950c3e072c4bb840b0669041e3438bfe81eb03d4083445d82c2189a19ac977048e02a46168b4e860f255410142d18196025e04b8780843b20e454b421b947222944aa86248243058c0b0823681eb25ec04c80270ec2328c27a84f309c60c1c17f82ed07e603d4090897b01320c1c17f82ed004e0fdc3b084f505a202643be87a90f4e009c4bd830705fe0bb465184f507ee086c0e58761020217dc2ec8561100e20144b0821d0bdd0b4646984dd161a010c469811b0bee15a444285d90e0a200c45241218242135c099853b12a62c346448461114a00ec25684ab0952319412286f903a208d4037421d8e0e1a4a10dc613184d03d618386010e26135c59d4099813201041fa84d701e9062615183f516a228145a9411b9312040204ccca3135225ec08d8099052a187c4bb840f0d5a00cc12380f70146319204cc11b1946138c279897b004e13d40c4897b09ea1ac435686af0236328c01387130131046e08d897b004e262410d86af1079086e65184f309c613d44bd811b11a6137401389890546040410d8613039617dc19682a31912306c3828b3d17160c8c02e86630cc2244c25d8a390502052448f848a843725dc2078b4283ff058c5c3411b92f6046c14a861f194626a407f41e792a628e445286870ebe20f208dc1ff1946138c279897b004e13d408d81898312048626b853b0266118419682a31912138c27981cb024230d4181895d046a019437c84a7094a09120c4c4d70a7604cc230832d12a6184c0c1c13309ae1ab40808bbb0ebe30e437c411b804e2b640ff8ca309c613cc0c482a3135225ec27a8dbd0d5a1abc35888c5023616d46ce86d3197e1bb46548b9114b60b2c3fe8bd908ba2f5c5f68233161619d40278be90d66206440d882917be22545768c2b08fe2aa46658ce117aa20b427184f3043a2fcc44b88b308e626d45ee8d0b106a2d246998d3b155e295442981cb0362079c10d89a903622f7c27184f3043a11745eb8b0b0cea013c5f4889515da2fcc44b88b308e626d45ee8d3b0da61bb465f8ca91722296c1658bd917da1acc615847f1552332c6708bd51a162d246998aaf0b6a36743fe82331032206c414882d106a295442981e7048e1cc445788ad0bda072c27184f30546135c1968183008604cc3cf8bbb047a1be410b8302843728e40a48b4e83cf28cc69d8bf30b6a2c2c5d28d9d0da62e4458f81e71a5e2a7452e8da505f636d43af87b9141237a44a38a6b124e229410d87050e0e290445788a9115622b43b4868b03c2278c346879f066a010c0da83d0831313d4013897b0312328a0f3c6ed197e32a444086790e36341c60e888a8313184c4a982a30d5a0404001875f03ce086c45288b10312254c30981010ebe229439387690dd2185439388a912a61c345448719041a18e4168418992ee103c0198887031210e462a873b06ca0f7c2eb82c502d90b464228816841b1c64388856e83ef07dc6d6420b916a36ba0ffc97b0546328c4d486ad0d5e082c14a861f107a27144bb8003081e091c07b80a318aa07fa105c97b0e261ac435786ad004e328c27a8099118a25ec35886af0d5a009c1518ca309c613cc4d484f504161c4c49d8a4112a61b0411f875f03ce229445488ab0d7e1c4c300870d15121ca4106898c84170b440f3811b127604cc0e587130546135c5c6832d1776198c33086f91226085c2aa8a391126052436d891104150b4635682a30202311408dc977081e288204cc2a309ae322430084e309e63174099853b065a11845dd86f90216046c25384a50952091451c81490b2a072c4ae820b0132061c37982d08b2b254c360859511492d664bb810d171d2d2668f8d07185e1c6a106c63910661ffa0c1c24719120bac3b8831b0916060c2e8820c9687328c27184f3135225ec01386ad0202184c51042fb8b6a2a9c6da8de918f90b461518c5d0ee210e401d8b9306ca0b4417d44fd86ce2d0a1efc3f709fa0f7a5a1c365154a089a59ecb9305d52cee17f8b93161925ce6088b7c8e9f25cc5a44121820a135c19681cb054604842aa8c350df208d4181405d80ba174225dc4bb12261d3c1274aa789f629aa54ac5611279288663d8c9083c325dc2f68a2103c1265629d8994950b2d0c61e823e94972a945c24799903e1e6250ac59d1129226644c88b7843222da3a7c7590b0b1d3c2c2499f82f6267c0bc4a1388ba2f5a4d1c407134527de66f8bdc8b07236c35786b11686160a4e5c61f0e4e14024e4c6b1152a040219cc98106722ad2296c4930a5925ce4b98c10937f25e45d281b11105109e46f871d084d26ee51a89c493370a0c635452d8a5a1352299cb3702262cd226ac46b139611920e0c1c104890fe6390870c8483135429983f904820a424b7c439154a261c01b46e1857625bc4c346df835a01d210fc6f70dc21b7c10f49978bde08fa28fc98106b6147a07fc0ff12ed25ce3758bf28ff7) (ReplayFast.packedGroup 6 0x2712138c2711b59182e425860b102d08964bb80a30449271639589c48c970cac14640f78156192c07b4ab1847a2ac25a1c1cb0a22082237ec13b0df927b611e89ec9677159c05485f29673073436480b8961b06b402685a2960719d43f78bad040222342ce86c117be21fe43f8aff84322df24f7c13109321192454c94514f622a20c7c18f0621130e4c084c313dd0266258809884ef09dc24846b7849a1ada57ac053046d29be1fa80c914dd2bb627d874090070d644014a7b863629ea56bc1cb12b92b4e122827506312a5e2e8820e84530c6c1908228951304ec12243298ba20ca45724a8582ca23e40d3441181920f72116c249082108a6116822894f709d418b4737848e1cda2d2c5a51749295e142876115ad292620380550152091c39d810294832604364892b1109044e4bb8b5902252886408828a94131d7409c49cd8aca27324f7c9470c0d048e0e38122939b0a0c57f49c5846e17ac09149b5809a0c424c4c73b07c5070e4c087d3038525d602985ea92d70914245804d063125562588c468d6f052435b80fc8463129c276422d846208b4122410f89420a32085c10b021e1412107c13b041d049e0e78126923f06c410047af8f5e1eac42c48ff8396158427044118ab2104245ac05900aa1a4a182c727060922ce2b08b029153226430b420b841636b244cc04d06420c4a445c97700aa158407f80a9157e1cea3b9c8790ee522163b18a490e812206608847e90fb0b1c434c241164121664528a2711410fae2e283ea8d7f055433e86be82bb21840ae484d8b76198c317475b8c461d6a089c113048920b64bb87271399206e67085948dd72d743758686804f2f440134819930210ac2ae84e0902b1a7465448138f3a234a401c2b518e514b6215852c8ffb0fd453747f5997e18ae376862a8ba7025c11b44878ba6121a294c551125614a237bc35b0ded09565e882548def102c37b41c1876207023f9cd2f14ad1fc608c8a568f331c4431847979576332a01ec03d0ee11e0e6988a568f0317f43cc46f78ac229ea36ec56103a61e5a35fc6bf0dee1b723b7c9470edd173e2e787f482bb300c0ae4779848e02a420580ac832715840c945d78bee175a3adc8370b6e29e2196c86906591cb6163888c875b33842a041c1876e0eb40e046f389660952370c0f104ea0e4a360cbdf17ce225457646919a3e34ca346c73b0e591a2e215853b13dd1a1e5ef863990fe08ae10c8b5c80bb2b94199805c845308ac1148a2c8c4f1abc3ad810084ab009c12a46138c42184a0acc15912ed178e40c85e286930d242f146259032206a2ecc3491035174e5f087f28b9f2f843f8459597aa20b22bacbd51a1515065ea8d088a631a445ec42cb85962f6223fcc2b08fd14ae5e18bd68a03072c63344db86b621f2239cc0d12fd0f9e62d897686cf14c44c043358a0225ea196c7d118450c1e0e58b38827304e42ba42fb85621e0a120c9cb12f5089e21c8226843715dc12041e789b60cb20c3c05907cd046e02c89750ba50466626897e820b314423340b7913219e204cc5a11509009e099802704721ab42a04027813225ec01380b70c42188c2d086af150902de04c897b016e312c0828119020a073429d811b10ee21c427e411b92f6026405b8c4b020a13d43ba88d30e0a20dc0808366823326040f341058236046427a802712f6026405b877511a613740c38947123217fc0828bf8830f026427a80b712f6046401389810eea234c26e8047170a041662581011836041208cc18710ee21c44c08118830f25ec04c80b7008e1c4c099823d09ea009c3ba88d309ba086c4a385c30bfe11840e5806f030d086e4bd8713013202dc02389810a7608f409984f5004e072c037877511a61374230818789ea1dd446984dd026608f462587610d4e040435689790bde05ec024818718a2086a138cbe51b5d07fe41b8a790b6e1b12082c2530bde02ac4bb840f086e10e4552873b00a203dc48840b7813225ec6ce802709ea328c4d48335020a02dc43b8871023314ec29540b79722296c16587fd17b22c2c33a8ad317ae2fb411981ff17be2f9c35988191a761de43bb82b1197e20dc3698dbd0d4e013c3568101112a184c5768bf3185608640e5889708fe22cc08c85e308e619e455d8cb3109a332c57a8bdd10422f54685882d106a02dc65f8d1f1a0e158413887050ad21bb418342718c2617bc60d8813102a25844bb40b79a662abc52a80b70db21c146f485690dda2a4445c8be31a0e09c417d41058a76041443b88710a57072c27ec5610a4d041608286a70d621ab4357883711a62a1429582530872261c05b870506cf1e742b44335930217fc5fa81e78db20402082c8370e26180453c8739175616dc0f3887710e61684362825312d6311405589771222089c207898701f203dc08980cd0e76041427e818283cf1c4c35786a7187a2a1435686c504a625ac62280ab12ee1b840f342fb9a5e2a7452e8da5141a21646c882fb1b1509c64668cfa816f14ec09981cb0bee094c2f78c1b015625dc207824701ee1cc407c80cd09fa2a9447f8073046e096c138824511f200e408980b702ed0c1e5488c3e83ff20dc38986010e722eac3bc87770d8a1c4c15886a70d5a0404129896b188a02ac4bb81e79222103c582873101f22d6427e8aa50226089c1228237030709c412d40998132))) (q (q (ReplayFast.packedGroup 6 0x1df2479c8f313a930c6618897e8a07140c4bc422d89e608b20a2c1c7028930061508c0098ff21c453a44ed8a8613b243dc42b10f52c6e58d89808f5b05843d645998b3225da36ac7d90da9303e0088c0e936b071c4da4bd590ee2f525f0c77717c131c612985a090fb2e942988a1318e230741a4850918f221f463b4c418466310263ec50906913106620834898f32fb452642c7858e1fba63bcbed17d21aca63ac2cb18e3038c636cbed046506ee2a8853b0ec900ae01581bb037a1602635c863185d05ce11e817280cf25dc04f806701f1307e3ec87d7020225ea454c161028206920c6c40707d222a4271818d183d06564dc81948f5b050c3d64c6992ee103c634477d8efa29b2560c5dd18a21dba4eac34109ea25e40ce89d515811ade4bc824d02921ada2c6c24b08361632634c97700aa0892633c6af047d03fe4bb805501fd318638c824498bf09d4075839298b7072c4c9410584de041262cc6b112f530c649d8c3093f725ec30f8a2893ef06c44bc47f58fea27ec08e45d386de174a45cc11d13ee2dd445c4c5589de0da2607c013181d314e0e88035181f098c63246d58daa303a627c2ad0afe12fa281c0550a0531361628087810e18c2624ca0d01f9311e65f86ed10512fe613482448f1714ec47f4327864e0c921b4c40706d1186e4bf861b0f1609bc5fc4c2d881e30b2622c27b056e0c325d1c97917461af46134c419332142216fc2df05b2118a61ec5670a1e1d9a508c4071151182e40f860a816304b405881f0904f284444b4719814201a41044443896a25e205fc27b017e0e62016c7110e322632014c02d0051049e2218126904320844138b75199525363ba876117c2253261dc613013112be11b84af19152cf620980a904f62cf232fc675111905be30a884b0cbd03ee3898601127605ba06cc0d901f530ae0e6870c9533079c615453786b62b82299ca990a6614dc3284c27975a0802208ca3507ea1042225c44b1b592cb600f8021184d08b62bd822c948f2cb42e8489d913e291c44e44e592f61c9c3864079854a1392034c06900f20e5a014c0290619309e2038b7e826f04dc0d246378c0218da581cba512f22e4458144898bda309a240c481091130e64898858986b03c44b54c2f8ace15843b544b5827606a44d440b5896a2602058c0b1016a05ea613c713184d30b613e89e693c325e427780fc936b0504497480f891613bc4da880e929b254c30989e08b1b13cc2c6484592ee199c422865880d725e44d4806b11f1195e32b89768ed3253439788ef0ed12b0627a8ac089bf084c26f4c2b95aa05f2581c1b116052ba60988ae8884f20dc213859b0e712dfe1518b7e9853154429d8884984f17ec50d4b6992ee012c5b444e5898a1392612c7df12c928665d38a18984723e4266425f898a2f4425f418384be060a610c35b0a01306e20383e4960f097c58341458256051260cc4f511e20c4a608c141169d21f643e804e981b132c0d487709813098c2ef4c0789961cac0998c8e980b25dc425830498072a9411b84af1803098c6394bf58c020cba5f2c42b092611a25f0c87312f926a64bc81a313520692017c977014a00ba5eec0a9169528be1ad8ae2943f1ab427a8a2f1561203e50f82448edf23c43b74203901e080a5eac1cd17a9122624480fc97ab14743b3432d8efa0cb25e1c9770ac202a412385f301f2019c1224a9583962a525e0c6c90e2624425dfc56503e923ee07580f108c1002647d8008834f091c02a81a6881315f42044009909e00225dcc2850ec20e625d3c0430c6913b610b84ec881310242c644ed894a13b2011c7710046168a5cac5610c192a264c08a3d1569290e4c084f70bfd27be57989eb13dd28761b783c48b7b16f438b86368b8714ec2e189808a6314c45db82cb14b627665c889d917710f4602183d093871c4c50e48a39486228a459ca8912f1044e334811290f7072c4e1487590ea21ea35fc8b3130105be0b786be972724ec6204b3b928e2cea558cb0d12f129de3898ab093db1c5c4f6430f91e20c3a4e6c4ef139923fe47f8980860b0c144bb47818f0225fa4bec7d1187924963e98a7681ef093407b4123886a048a3eac2bb12f91dce3eb8772884f2494213468b8d162602309c7d50c252e3e3ea8c44956f2adc4c04b8b8036005c0df4b89804200740df4b878bd62d2a3ccc6650f31256647489588b7f18c411e85be96f327740f54935807e24d258dc86716f1023e0478b1a926b0c844964931926224d44c64b85817a2df25bfc48b16f92bb6576898096fb0c544d48316910b22144c04b7784ba2c1a591c97b0d922c8a5b9cdb11bce3082102c4310ad501ae03c806b04092dbe10981a90a09057e109815e943b1c5c50e8b6e9313103c4c44a898b46068c0268a888d6f1adc506c9d5033901de277805500ee279a501cde714ba070c5018a0c967b005400884af0ac20e42159c24504d20aca19bcd311539083e109820e865f19cc59e405d8426085402e832f066e0912192c32515c900f601e824496df242c12241c1876a0702542c13b15092d6611a81f08bbf04cc2ef473792f213ac02a8736861f13d41a0830d00ef27d4187406780ee019c1cb499997ce2934600899895ef101c1418af690f719d43f78bad04022fa443d874f16052d4e09d8213040e08140e68910962f29c458b4b5191ea) (ReplayFast.packedGroup 6 0xf5c39c83d50b89038e0ee86bb174a038c126805919520434397864f0e422894519863d0e4e2c7c5f982c7175a247c2988c8f0466189414f8cbf0dda20a4138810d0e4e0a7c2038059054631ec0ee86bb049a28044bf84d710e224ac4928133185e3164357816715121cc4473835b0a323182138c9811bd20d6c2bf8c1d140236f426b850917222d1c0d888f5044e1cb440d8d9d00b62fec4098cb1134a331c2ba897f054632a46c58d3b12b2098c5378cfb16161ce405b883310721a0c45c827113e50a7e35d8ba5021a193c58f82c7175a247c6548727191e2fcc31e81dd1a7601642e4829f021a172432481dd12fe21c426b861d02661abc0808a3d15121d7409c85150a16118a14fc9811bd230745008509172206c4396805b17f6204c6588c8512fe2e9407182c7175a247c298823319521c9c64786250a12304c388816703622e4426b86af0afe36f42bd857706b62fcc5198a250e421cbc6c5824d053e1cc40a3848d0b26120407e81af035606b423c89cf04de09a451d88f916122554258877c853f367401b8b0b0e7202dc41988390d0622e4138857513e633ea01bc22708b60a7c01b845318e2240a229c26304d2089c06480371206241412980810bc2114a4acc29f1719043635d81dd021a260402c824d0d3e25dc07a80d90e2625fc384816712ee102c1f38aa506b6245c4ce81c5044e1cc43cf83d9067208da086c709021a25fa47ac14709de1afa208c27b056a0e7402f8b7c87ab25dc054873116d22f0a0a1c97708160f9c0a183d502410ece4bb840b0dba1cec4ce4339960e044a0eec97f0e26180419c8a250c7a077441b8637143616f402183b283bb0ce432488f506721c9c31e8a250c02093438984110c622e9c0ee88f783962daa47ac9810c3a29043d9c7d70201077641d856106b624ac4388c5f11ee316c0e5869f11fa135c09981dd0f661f860b388e68f672d0c65380a7146a0382208c35b11ea308447b801108211b0e60f86c286730164126833912ee102c1f38917133a1d6c06686af1842171219cc059049a25dc19c810d12ee102c1f3898106b619c40668c20821b25dc20586bb049a1c4c02c892b10e2317c48b899d038a1f845008b3b01b2059c3cf87310225027e4bb809f021a03e206cc17f01b10ce614a86230c42136c3d983388a8332142a04637906e18da409cc1d192117164c08a3d148104de0d48136897f1f6452043eb8152158456b4143828627821e8c1b7036a18da06cc1b507d5034606880d8845f2564469889b1142237c1174187830e17141e842ab855612fa247c78910250fae1f583d080ef0a0c2098076891b123424786be8bdf040438385ee994f159c49e478b8f1626021d4c8630751317e60f89188ff72fcc10c87fa989f1bb41d64c4997f6324261ecbdf1931245e4bb840b122d30b66598cbf1926331c68285751a3e21042428d331a6a1b4c6888d18974703bc1784b79835a013403a46378e2618da104c48b041228b25a5ccb30d0506f60e485e8821f06f4087409d813a2d2a239c83708e501262638048960b0594265890a956b010c3b84a778996313a532cd1102311c4640d87cf0b290fe630f871107f1291e2d88a3197462e422a0c3ad0a821f3e5ba8cc68e8b28b417542098142155c11182088baf25fc3ec85d68dc3010c3cf4633863609a417543d5802a004c4c38c2c870f08542ee8a4686fb131c09989cf08c221dc2a88ab6807323e412280390ee10d66101839d0276017a118c0a912be27745184027804e25ea06aca2d045208c2022c5e11455009e34f835b12fe1d141238045039a26045bd835f128a1b641ae835900aa104c15180f5046e1f2c0a08387121208545bf848b02021d7418c8139004d01161ad898110e225fc022897b16f628bc2b387cb02c60dba022c97b0fc218cc1ea835b130221c4517894906be30f44bf874112561f2c1b78045160a02a4101813b00aa104c081837d0aa217fc3e7861f01aa19a4021879f047a04cc53282450dc2317c26b84608fc30d6c4c0887112fe0d6439d897b16f628bc2b387ca8c670d6c4c0887112fe0d7c1ae8055082625ec5bd8ab5145e1d042b3855101520df43e58103130e0dbc582861f0cd21f8406a80430c661e7c162823d14ee04cc5bc47cf92fe0d6c1af87ce8e8b25ec4bf835b0ceb051c123856516f602a4101410790ee10ac08345b18cea080429589db0cbd0ace2d882b28d7f31244bc445b91ea28d2229c26f11e228ac35381010d5a25e43ae88f90e8a267c60f845b08a61afa652ca55153a243a64cca151923086458e4a7592ee2c7c519888e921f29744874791814e261a1d7c1b1194107164bb824703890ea64938c1f14e90cae47c83a9075e2b52194c97f12761e42192c32506561742192c3250651323e6018a4c93d7197c650446588d227ac23249f797e608645fd88808d7b274c02d8b910d7a27da52cca591881322e55c8c0318fb08cc5268c7c90d70b1c435454199c615022bacce30ae916566718594957733842ba482195762082642cabb1999304e554882088ff304c23f45318a622fb2071c53101c50b2e1658bea98070b2c5f64ab98596038a3f1c7e3112927563f1889693a71f8c5f446758cea2ae23f7c6750fdd174e39d85d28b0b055c1b185848287274c1b48143130d21fe1538c0290eb21d443f477d90e6)) (q (ReplayFast.packedGroup 6 0x4361d6881501b103765328a9c81b707e40fd86be8103139c21d8080819307f45fd408182ca29da01bc03700b2187c0864037813e1c4c0648307006e036c4bf8837013e1c4c47881891856081434f86af02ce281438681b30d8e1b142d08099000602042478a7881b7027c389820501b625fc0c480dd013e081438980370d3e059c4bf8c2b140a1c3435781b30d8e1b1404c8003010103764bf80370eb61204389809f006e1a7c5c88a5b161616c4601897f106e1ce43ad81b11b7a32fc1e88d9d1856307438683350d5e1ad436486c703fe2fcc5268c8b174a37a42d080990e92142432f8d110236311c0678a331236089431f8797163e02dc69d845b1b1624ec46d89130db6224a06dc57f0193087c38640818ac2101c3ea8227019207d411b82750bd2020406e80db0be108966d68daf0b1622f445f8488844709744bb42219172341210fc6c9130106d607a8a1c806f25fc0c4809f0e2600dc36386210e1906264c086c910e224ac25f87410f6500de04f8059006e0cd4120810d852a01ae4bb840b12ee091c4ce40378d5e016401b861f107a25dc001825c806f087c035810109ae1c4c04f86b50d3e059c00181b318561abc2bd857712fe01641518407006e158425880d704de1bcc5fa85a3063a0c6c47c8ad50142088a01bcd110236171c5198cfb0e26027c35a869f10fa32a460e8b9114b6284c6478509182616240b381b1174a1c343648de903662fcc357857f1b7a28144bf8d3b1b3a016411380371616197c0678cb101b2347442081890e7618fc0864189963e02dc34188b91a0a239468c8aaf14aa243c54e8d2f1216327a035c22500b20a8c2038c7b0dda32fc2b08713013e087c60e857f1b7a15ec2bb8a0512fe180467d870d18561b240d986b50d3e04046f48ba51722061c509887d0006059c414858900d633ec3768ca9197e296c6478509168e0eb400180590546101c63d897f0da620d43768ca9197e296c6478509168e0eb40d88bf30c0234ec6ce822714de2c2c316865f1076033c0da8935134a321c1108d0516922d74699871b155e23345628ca480d7344408d81891a4a349c4d78bef00560ed42d184e3120e01ac2218141048a122c537803f16f219a431a425d848e0eca111c22312b9089614a861f01fd06263768cbf183a34ec6548d9d0d6a1a7c5d28b91142621f40d88a5b191e20a42848589168e20bc1d68d1d1a662abc52a890f153a34bc68c8d05134a033c396865f163e062458540cf97e6033a10fc4db040b1c4c04f8c2b0e1a1b245b541e58ec223c445281e5070107f60d8805a83bb089c1128236836b1b744c44187836a061a0e0ca85048906de02d89f682870ae42bf8204813f1c1c04f411b92ee304444540c7818e21fa07dc9770e7631a411b40e18d5e290a06fc797189d03666588540808b23c402240d78fa21df2067c05b1891027e0b3897f013e289406c863d0c6e010c0bf8601106e16f406b87131436077435d824d00b203841ad8731106e18042bb857b0d5e0ce420380cf035a037c61840e190c21abc54440df83822e52067c17701be033c4c840d9813e035c51280d90c9225fc4c08b1b0c861eca06cc97f049a027c393835b03ba1c4c34f816701f6289431e860101a2036417988f905461c4c30080d1021a0f2c26b80e0821b0f8c1ef83f50e7103ee389809f144a18f40ee869f0c02034435d8727049a01640b38731079e0f0c17980d909ae1c0206cc4d70ee103460208ba6813f077435d8059013e26040868270813f027c4bf40c386b625dc20583b3015207142b087310821027e34f81670d5e06cc38481dd0afe016412680d70d761c4c300825d0236035c38981dd0e121a7c0b386011276016412686bb0aee15ec0d9825d01f61ca438f88610afe0d6c4bb840b11e2011c07680d9013e23c44bb840b07ce0344061804107c60ac451a88610d3e234c26e845c813f29e431a8833107206dc04f85ad058e21640ae821f0f4a093c47588d30e2a26344a7828e8237046c61d835b12ee102c48b83d51435046e35d811b0bb61e1402c824d02861ca438f88610c0225dc205871301b206241518a790c6a31ec4198839013e16b447c84cd034a13d40a488591146234c0fe82fa84bb15fc1ad897708161aec12680590766245c054899d038a158439883cb07b2104402380d90c6a044c12e827306b20bb2076c6af0c26038e258862681af25fc14f863d144a038c31b817f0902016435d80e3053e18f43248727144a18dc0bf8601106e16f40218739049a0d6c2b082270d5e059c398840701da09345128601106e16f439381670d5e18dc021873908a612c406b82f3802e007c54a40d786b6089c2b080d70be6029c4b7898716ee29ba06bc73111f209144d684cd01ae01d417f40ed8faa0ce423c82f301da1e442f944818d5e1712179c8f9048a26b426680df01ae033c03a82f307c511e62b080a10e3207542574339971e026214fc97f03ba038c14f898106b61aec02c824d12ee102c1f388370e1206cc357816708f2033406183d9154a1ce419c8c3b07a911e612689770816267222dccbf1966324c3888cc70aea34744208af119050ce61ad897708160ecc0e287310671114e3848c4b0bdd0b1e24685930aba0cac1cd429f8d76038c0ee805904e325fc4bb840b049a249441b8917133a1d6c38486af02ce) (ReplayFast.packedGroup 6 0x362c3f888c716c2215c22d848708a61ee46da89b71b5a36bc6c884ad117e29c426e4531858e341468c85308d3b247462f468d8ace1584303411b9b3a362c5ef8aaf16c2187442b8b8b02361fec61f88c7066e36444db8da108b212bc2438dad1b5e114c45f87bb0b6618f230ecd9d1b162d8464f864d153e36d46c88d8b1b3a193430e46818bee309228ccd190a31193e10985048b3f22242cb453d919a1204557853d0da620d454f859e8a7b344414f88c714c20cdc6c8853c8b3f2984501453194c22abc5b088570a62116c6d68daf0b9e12b445f845314e2167a324cdb5095d19065198882897f364c25f453d897e133c29e463f992232644f884088c7b2a4c26d4637963e2fc2319c59f08a518ae3f78a468c3b3684257c4af16e510be21784ef126e261c55945198fe6121428c44e788b6139a0fcc1ad035206bc0d581f885131c8c14445f99b7a1ee22b6cca901b215b2199c33300e917be55d82730d3a2a8a2e4c7c915b61722244cd8b09110ace26b82b28adb26942f741a5848e06b402586ad0349156e41a8691090a15b229ec45b0ab5139e2738486891312244db87b906fa14f424345f18362309a2f7cd0508f2346453084810bdd0f660d883d88b93214c1d685c88bdf214c5578c808bb712c43aa45c988a22614243897106f9171e22985ce8a7b14f42dec857095e126c6ce459f953e1ee46c889b68b273644244458d88f2346453084730adb214c557845b16c2156e2438db509cd14c65308aaf0a33214c5b0845b1b6a173c273c7b908a51376697868089b723446d944cf94ba215225fca5d1b4d12be541885489132a0c6d344819a3e34d223ccd1d107d11ce68e8d3488bb2ae4119445b9bce216a22ccde70fd1114e6f387e688a337a442d437d9bd21f9a0c6c3f305460632138ca1706f9003600689ba840b158c1024011802209c221dc8a912f1109e3948ace882323d44bc432788e625fa192c327064901e62148078821f133c087440987f21f8a0a2c42f02890fe62d889d287eb031c04f8981124a25fa0b7c7270c3e05ba1ecc86b04010f562c48834879f135c31983ce82df171c331816e87a315ec2ad858c879f2d5c12242058492102208ccd9d1a2204644638a9d1b2236844db87b90a7a173c38587b71b622a846d68daf040a2a4a118c2470461027e4bf809f07871ac435783070b890bee3f78bad123e223c0fec1fd1891027e34f809e845f250446a40c385062efa04fc97f01862604203835b045e030c4c0809f018f1f5411380c6813f027c17d42c79a220b1a1d8c3f30aee0f9217dc2fb1396187c38982a30762030c1d9c98102ce04bc0d484d7044e15840bc803b10fe029c5a943b189ae180430f871309160cbc1acc269048a00fc49a8b7907ee19a439c42f5854607dc56d859f1269027e04f80c313020d6c203822f8ac20bec0fdc9cb039601a204fc09f0faa030c19840c786b6031c3fe409f82ce0bec30f88370e26246c3008969143619a45d586a7018626041ad84070ac2027c09ac8611276236c3a889131726224c2f6828711f204d422c84510a4e07344888443135222cc12281fb16f20bd41c8409f983a2e4452d8359161616c4647850905f61a9c43e81b1174a197c06788210186260430f88370e26246c3008969044e162c53c8a330eb62fcc69d8de91b7a362c04f824712222c7c36381ff016e16840018cb3190a08bc1cac8f1091d027e17d861f0e26180450d866917561a9c061898106b6101c2b0844309ae122c0fa8b7904ea064c1348c8d013e0cee43b89ce845f101c688845b031336741418bbf0576062204fc77511e20bec35384430c3e20dc38986011436199c3cc8a791756030c4c0822d06b6101c2b0895b09b2234c3c78795013e07340ff8b6b0eba15dc17f89a90292051c01b822f0f7d027e47882fb0cce180430f8713018626041ad84070e1a1cbc320809f12661efc3b88bb911f20ec419d435993960bea198c98106b62ccc3c542ff835a0bfa185c5dd139901a6050806912b90bfe195860c85f7030c179c981044e222a163c8e504e6347214fcd11107e347467d80d884e72aec3e78574826f058409b427192ee02a4205868c840b22fc2568a7081e300d429340c392fe1b0c07880c30c3e2f0434f86af0d6217140c981670266135c4738a9483eb122c5bc8244832709d459640c392fe1b0c4bb80ff00aa091c14a8b230d5e1ac40b380c30b89062614184ef061a064c57a40f18d3e25fc163861f0e26059c0c480f110e21b244958c5f0eea256c21340f181e21c4c36482c702ce062430f89110d4e21c44958c2f04e61dfc14f84070d861abc0fa85c50156072c1c885f30e320c2c1848c2281e3135c09986c9122225fc14f8871125630bc36186af0d621714078897e83131b24163861f0e262444353869f02ce110c26b8133133e06b4102818883eb1abc3588a3d03ea240413842c78d9221c44958c2f0d8625dc02a80a9157e1abc35882230b890a7e1ad835f148109ce30f89bd11b221c447589290e261b243008c5f0b3618c441983f90ad903c611388e7152a09a423380f101de034c5fa86e50729040e334810284e31abc4e4425d996618aa10dc53b15e508160d581af080e0d6c10d8204843f0f4c1cb4205845a07e65ca83ab065507d651e85f88367135c23288e70bb9046e00b80190661))))) (q (q (q (ReplayFast.packedGroup 6 0x12146888cfb1a0a34645008b9102ca13ac0c9861f048a23e41e7813b01a2069c69d866310de046a0cbc95d0aae2882058cbdf1946042408589810dd22f9c60e897b054621c426b86ed1b3a32fc6c58b0b0fde05ac165897f0fa61b4c39e8bf3149a086428485e3188e065c12c8d3b0dca36f41928ca9191224d45fd8b4719f609bc41d8b1d10360eb43c089a50b1602c20cbcca302162604151887112f625fc09989470fa606ec30381cd0422135c08487150dda32fc60e8b0b0fde2f7c1658ca302162604151887112f625fc39e8a4d0a1204cc084861f128e181c3e981bb09ae0734108823b094a17443558ca9168e33ec1d68d3b02d6178c623881b167208645f986d3036236746c58407032e101c151813309d605945008123181208141898053138a0dbc04180630ce20f3c1f084b905bd065e6de8a01172216c45f38bfb163a269468284e70ab61fec0fb865f10de2e9402a824717ba2a6c0cb838b06191c560f885d104d2129423083f3064a2ef2374cb0b0fde16c42d2c5f10b4a2e42372ca0116091aae0e688370d862b9a252c26908c20a8c010801f093e12943848403081a262a244c6ed075a33ea085c109194614ec09984d7181e25fc500897b0c3e0a8c0f3810b0396089c3558a010216072c099853b0422328c24480d48d57101c0c9835b0ac208b40fc818d106e1f8437885d1014e2b9c319c121156906360c6819180d21bc40538121048608da06ac1cb03ce0a8c26b8133080e064c2b0822d031a15840e5853b152a17444e8895d124203520c6c93511ce22640c8818c891325fc651810912f6187c69d8be10da61bb465f8b0b0fde2f7c1658a01172216c460e8a5910522664284810b04322f9c5f98bfb163a1e5c40d81cb028636f40d881330a7636746c5835b0d4e2e9432f87fb19262aec41a8a6107ce23fc0b9885308a2121c1be87b91b6a2d84557869111c1042e3768cbf16161fbc5ef82cb14022e442d88c1d14b220a44cc85090c6632a45a3881b19460424272897b028636f45f3897f09ae06c4099853b032615640858d3b19f6122464c86818cbe0c0e3538ba48217328c084853b0266135c27281930ab225ec30f8a01071218cc393897f0216184c181857b12a60e240f382a309ae04cc29d823d046a254435886af02021684258875f0ba21ba405c889b113a0b144648a6d04de118419784a914590c0e2e883028c67328c084897b0c3e28041c4897f106e13940f384d7026614ec203819306b6158c11685d103f22b9c2d3c04302ce1dc22b1c97b0c262f84080455992f6187c2d388ed02ce01bc4e144e592f6187c26b81cd18a613940b38525807627b228fc84d12d208f429243678ac22842085c40706b6079c09982a30a76147c1b3810b0ab22df4516822916b10e360e58017003a180c5ca432597c20f9a108c21116b10c4e15c840709d62d34189838d07160c944ae4525858a26521f3c61f0d62040427d868081c31ac40704173906e328c6d686e508921aac48d804302e5042665180ff0212260429d8ca312ee009c1c7c0cb019a2a9447f438989ae04cc3f0431598a228e2121c03b079d042e1c583890a490426651897700aa18cc123897b0546103c02f8977081e0a8c4388ca30c66091c02a894712fe1f4c0dd86ef026601cc085801906422dfc18884f50d9d017e07f81c5019a1a7c08485eb04c6200c13d80bf062a1c5402f410989ae04cc4bb840f00aa071412383e703260a8c43889450072005c54d810900e6329c5ee85630a92052410482428073064c5bf838f0071042e26b8133081e0a8c12380550e1206a4109813b0b822ba4282810b16b223cc11d8c51114a0a1452b831509e628b238ac6a70e17059c2214709848a193c53346ef839a072c2ff46cf850a0e2c4b0464f891609140698b7c8c7b18f43dd4633994625ec09b858d96f625fa09bc16712ee091c35389770826303c29d84d70266015407a819307ce2804629823711ce01cc09b824489cf362c41a8a611b3a139c367407380ca01cc07c438f84f604821c2c58d17f103561c7838d070a2df406a848a8b1b04c43778464848730641218b7c891332a46c584888adb12b43274489853e29846888cbf19522d1c6ce8d8b196226942b682c71a0a36b46d78aaf1a3222fc2568b17091111766888d9d1b161172061c40704fe030a262c7d3156d13066c58d1108f229846ce8ca91962269422ec2c71a0a2abc319858c82d70b2c22e406d9b5a36bc25484a30266073426282a507d224d426081f716722d64036816a87d30fa44088ae516b11c0616384dc8dcb2b6c2c5806f047a213236dc23d0e2e05ea361c5b70f1225f427d44e79b161a444668aaf153e2d846c88857136e139a319cd1916c236b46d78857095a22fc22d8a710c66121a35fc11115c91466343871a88d32f9423481110bb9136e6888d05058e14620cacd1119f625fc6c588c701ba36446d089b708b2173c22987bb1b62136c0ca8dac851706fc320416b80e20a2a0b4c169006700cc50e416982d605a450e46bb923a1d4a35ac68d157d19065858977163e1902280c35b019a032c28045e7961629d2298c6d5186d05d66ce8d111b1614c2058cd050ab5012626281750076010c02482ad181217ac058806f03e207ac12282c5050e09a42f68461164e179c41b8bbc89bb34446828d191b3a) (q (ReplayFast.packedGroup 6 0x25dc4bd897f00ee020433a4077994625dc07a897f106e059426b813312f600e43b98a0111ce01dc43b8431086610d4395873d0e7617ac05182bf194625dc07a807710ee25fc4bd843114021cac129816509ae04cc47380390ee61f4c4a3810b0376181c31186ab042a17441348ac104e10afe205836f0bd21bc4162868d0dae13ec41e85b70e0a18b203bc03912fe1dcc4bd810112ee328c01c897b01ea25fc0b284d70266280447388f1057e1b643108076857f21c43e989470ede0f240dd8149131e302425584ad0bd6091c04e86b112990aee36c87df0ecd09de2fb85bf13c6166c34e421b8c3e1c9c0ac420f9a3218720dcc8f1109e109a0b0c977048e02a4008820f157902ee09981a90ad901de4bb812300220dbc054840b02ca04cc123883712f6094c3ec85f7057e27143958c290b7e2c1c2ef861b16d202ec1cc83b700ee0d8a085c4fb098501de47c86db037100e601c80770d15020e4c0842b0a762064502873480ef328c01c8197080e328c01c897b00ee042430f82a309ae04cc2778083039a0724085821b05ee05844a385c284370c3410d827d02ce244429285ea843725ec3538410821713bc18b84f104fa25d2041cca3054600e44bf80770106042c0af880f028e05120cbc27f016217ac3d680c282c30a8c277830d085e014c4b18462828b1594490410b92f6252c36886b10a61020e15184d7026614ec21581e7043618a423281450106072c108810b0806103424941458a76135c09984e50ab101de03b89768217005c00c880e821305840a24083828e13bc29d842b0396157c041821500ca2572058c4ef00a60aec1b440838bba09dc1224039997e328c6c58b0b0fde2f7c1658d9d02121bb4085898109ae21c44bd8c1d0dd22f9c058899914b21424414840712fe1cf45f9821917f62c743cb881b0106005c00c8321007e2de4372869f11fa00e411a81c90546226427184f31b7a00fc1908b790cd226040268c190032005c43884071a22187c26b823d04761e7c2c0848f0d3e20bc6548935134a0bd401c8cb119f620ec26d835d189a0f2c2f440838dda32fc58587ef17be0b2c60e8ca3021626043748a591052266428482a310e225ec4bf873d04322f9c5f98bfb163a1e5c40d80b1080e020c18985430a9233ec06f838b1b7a065c0e68a01185223f469d835f007613042f582d5170a30020cbcca302162604058897f10e225ec39e80830626150c2a4838b1b7a1bb465f8b0b0fde2f7c1658c1d0dd2296441489990a1208645f38bf317f62c743cb881b19f6037c0cb8ca3010604240858981016225fc438897b0e7a0c4c2a18549071628045c881930df60b146de86ed197e2c2c3f78bdf059630743748a5910522664284821917ce2fcc5fd8b1d0f2e206c6888cfb01be11e430f81b11b1620dc353896905bd0e2e0c984070546135c09984eb02ca28041028bbb02fa23f451688f9007615cc5be80a10302061413d8b868627020c65180b10326042c4c082a310e225ec4bf873d0ba21bb465f8b0b0fde2f7c1658c1d0dd2296441489990a1208645f38bf317f62c743cb881b080e06c40998d8b03e207340e481c70d1a0c4c0b28a01034d0c4e6de8a011722183c47e803b06de17ac05e8b7d15c233ec16a886f195226943fd8cb1185a1c6c38041a7980e183a041cca30162064c085898110e225ec4bf873d0ba21bb465f8b0b0fde2f7c1658c1d0dd2296441489990a1208645f38bf317f62c743cb881b047608d404181d919f6037c0d38dbd032e020c0ec8ca30162064c085898110e225ec4bf873d0ba208f411d8235034e28045c88dbd0dda32fc58587ef17be0b2c60e81090dd2296441489990a1208645f38bf317f62c743cb881b1a2233ec06f84790c3e06c46c588370d4e213416fcba5193e197c4c287fb090a324c6598d3b08b9069e2a18ca302162604151887112f625fc39e840709d60814516857316fa014c13d89c504a6029c4ae856703761eca041c23d0dda32fc58587ef17be0b2c60e8ca30212042c4c086e914b220a44cc850910e225ec4bf873d04322f9c5f98bfb163a1e5c40d80b10326187c0d88a331b16020c6de81a7039a28040e481c70d1a059c39f891117222e94221865f048a1fec0508cfb192632cc55f8c2d058e08dc26e80f50c6d069e0418dbd047a328c058819302162604438897b12fe1cf42e886ed197e2c2c3f78bdf0596307408486e914b220a44cc850904322f9c5f98bfb163a1e5c40d8133034e07b4162861f130220dc50d8ae7023716dc247879d11de23a43578a3d0d76046c4f141a7891233ec0cbcd3b0981046e491876c810708d411d823d1946064c0858981054621c44bd897f0ba2101c084861f09ae13ac0b28a01040a30240418029839a17ac353868d12a22444465805300762ab40148023038215cc35b8285035e0eac516885f1141020e6048ca309d6042c4c082a310e225ec4bf873d040a04245008235047608f40c985d1080e187c26b813303da0b1404181ed058a0346275820502ca08d411d823d080e286c5d58669181a1dc40fa81af0142180c0cb408381a20284041895d138a155c0298a2d0ae503466c586ed197e2c2c3f78bdf059630746518109021626043748a591052266428482a310e225ec4bf873d04322f9c5f98bfb163a1e5c40d80b119520a7c4d28cb1058e) (ReplayFast.packedGroup 6 0x5ac1658a4d0c4a08645f98d8b0232008c6de8139183a1ba434f86a70a122f9c5c88ba518262fec32f8b1d0ff632c43418c850e221fd414f85ef14c2117467d40238046328c0c0897b09ae06c4099821917e601dc6548bdf16160ab409181d90af212e425984bd0d3e3074374890b17762e445f38bfb163a32c4024809d16ea047434187fb10de01b204ec181043230745f98bdf19461ba45f38bfb163a25ec0d88b0b04ba1fec3404049830208640118c1d17e62f7c65180670dd22f9c5fd8b1d16161fbc1658a4d0a1201dc6548cb1190a362c69d804919f605ac3128c130b120a7c530897b0232135c34f8b911a2204cc25e8bbb0af207646ce8a33058e2abc5b08857013a328c0c0897b00460ab426b869f097a242c0998bbb096612e42bc81d9024601b607a806c813b2c7c35389bf01ba231c6c889b71b42116425784870946114c2c0863c80db0dbc205824700aa30042f585d3128a082456940238232328c0c0897b09ae06c401c897f1a7601dc6548b0b0fde2f7c0b582cb149a189410c8bf3183a1ba42848be718262fec58e8cb1190a1c4434f8b9102ea328c4bf818112f61a7c5c8807719522c2c3f78bdf02d60b2c5268625183a1424609821917e61ba45f38bfb163a32c46428711023206c469d8d8b024605945828cfb0092344414f8a61013a06d443787fb00461a0c3fa8151058e341410740239b1600e4033897f1a762c2c3f78bdf059606045268ca312f630742848077195205ac3128c1304322fcc3748be717f62c746588c850e22012414f8a611a220ab467d869f0266135c0b28bbb160a07640918b91023206c44388d9d09d6101c2b5843302d221bc3fd86830fea0b1c6828aaf1a3218740c581cd0bd60724353868d0076008c0298c07181a0f3c55681af01b608ec1d5860d07260f1c036418b8cc6055c0aa8b1f055a15ac34f8b91183a002426b8d3b17e628cc6548b0b04c6362c5b088570c3e03740ca8d91049a26dc6d089d7095e211c6d68daf0416128c22584a9117600b45af879e82eb36f43538ba50cbe1fec34187f502720a7c0ba8cfa827304cc4388761128e1f4c0f285ff098a0aec36b81010bc21c1c09c874714be062c4b3420f955e083a04ec4d7002610cc5e882aa80db0be4496404996161fbc5ef82cb0302293460e850904322fcc65180670dd22f9c5fd8b1d00ee32a467d80d902ca076401c897f12f61a7c5c8816b0c4a304c6588c850e22046430f81b1026634ec47888711b3a28cc6c589470fa61b4c1e481e50ede17fc0dd86ef106a05240248a61013a08ec58f886f080e01b43fd86830fea34143488aaf16c219246d08d9104e32a7c46682638d4e26fa08ccca3030225ec033803912fe01dc607835b0d3e097c08c851518ba09a41518561044e072c29d897b0c3e135c0998407071a064400c890b007e24d409088fd03ea20ec1e580a7047a19a462685d4823300e40338ca3030225ec18386a71b1625fc69d8b0b0fde2f7c1658a4d183a142403b8ca902d61894609821917e61ba45f38bfb163a32c464287110d3e097c14f8a61172236f41138c0f036236745198555163e21bc3fd86830fea0b1c5578b6110ae26fc08c8cfa84bf15840e58c1f09ae04cc47888710ec2251c1e481e50ede182c0a489210c8e119c09c83e683b313a410241a58866097a0c0c97f00ce00e4056cca30daa21c4478813309ae25ec4fd861f16f60e2435886af020223b429d84e5015a1d74037846718a2216205dc4ab08cd02b651e8a09047d019e6518977015a08c4056806712f625fc21588770e79027605d8247160a027413484ab04e102b65008ca312ee03d403384d7026625ec01c897f010b06040c5808512ee102c28a851d0a36144421c850100d20582042c2d511e202a4123840b10ee02b4054824710ee00540e380850f9624245c385670d1a085413486d902021f5c3ae81bb034902b61b780ad0ace1a3436c8101024a1f5c0dd88f110ee181c5ea84fb00061d7409c85d3034902b60568c5715c106962a988a4831723c4123887702661f4c3b0894707022f544b081bb0292144448482bb042a040435381a502722b04230418190ee1b444a4873d145e303c28a84390789019e4bb82770816328c07a84d702660afc4da836f1402019c651897712fe21c415f80f5136a02a4123868d039a25140e2880301f5019e16a89770152091c101813b0be624f412285eb00ce098c0c5818108c607640bd42d582ce242a15fcca312f625fc4bb8b7b181e03d44da80fa84ef328c4bb8277046225ec4bf8b7b194625ec13b897702661b444a585c309ae118c13180f5024e00d41b282370e76025c1598247005d09de4bf87d3194625dc01c897b01ea135c0998761128e21c41c081bb0292118c13181390bd624bc11b8253020107164bb840b04c609a439d85d30d9501de03b803912f6328c358861f12fe20dc3ba84d70266059c4388773001213ec085897f034f1ac43b988710d3e13ec0b381230202187c41b84d70266094c2fb87d90c8616fc5e6863b12a2069a085c9bd0202256c46f827680ef00e4651897b00ee25dc4bf8081906e1dd407a84d702661dcc35786b1137a059c4388101107a13ec51e879d11be235c12985f70c8615a459380ab13da1b6c16e8a4b16f61aec30385671286091c20585af040606040e240779946))) (q (ReplayFast.packedGroup 6 0x2dc38d88cd153e0b746ce842b01b6268a06bcd8b042e2a7c466871b0d3e01165f98332806f02f43af897912f62e3c30f86010e2623c4425832d0bc2035c02284d704de1ab4379832f063a0c7c19183010f7e168c01b81ab0a59034e0a780d286672e440d880b685f72fcc17d432b91ba19fc2dc8892864f0d6c17a431792f625fc05e892511ed062e4bf86010316319a05ec97b013e2f3a047c0a9017a023c1e243158ac2202c4b042dd85ba0c52107c8e310ae083c2438453053f0974547829e84432d2c11043159b16085a189c43706c23002186c1bd15de0792185c5b51302087c1d681db130a2abc52a8853041e121c229825d11c62a7c04ecd19192a2d2c64b8ca9197e236c04e428b935e305414588c685ff12fc267830a842f164c2de821705fe121a16fcd9d05bd0c2e107825d0b8d0bfe1be82f784ba0a7c24d8d9d13410bd61518c1a819305a406442df84860a7c10585cf043616d46d8409b865a026a164c979174a0b2216ec8e310ae085c243837d05b316d412e42c983621a1a163c4ef0546279457b8c34857f21d431c8cb309050ace3f785f10c550aae6db8458853f36dc2fc42779b6e1eea12ecdb50bf1090e6c98da0843f32cc642421b9b7a326a10bcdbd08a1083e6de845a841736f442e4207903611e20f2c59508f1076e2c48478838b206c41a41bd8b2a20d20dac3f90d6506ce1f983e8832b06a417f40d381a625ea083c195020d003e1d78826801b003c00641af843625da0cac1690d7903b635880ec831725fc49d8b80830b307c43389271501060641e899682f332241224175865a0f9a0b4c3d90c5505163428953115e23c443089c681ef25e45d280f682332c2c4bb8b1f14662752024cba5009225e2083c1b1187903de0d889ea80a3014407b40f393021abc3588863124e1dcc51e8aec80cf04ec03340db81420c2a069cb8f020102763ba89bc80d3101c2b08069167a015437e87cb07d629244c480f30e1e138c572409b92f6184c0804067825a2dba01cc97f183e0c9a015cb9107f22f7c31f8b02803f005c00f4023804626040e58ca30046260450080db140a00ac29d88ff017600e4651802313022804015868b11e2036c032ca050a7623fc04d81670ac215ec502822703ce135c099853b121601944e88921013a029c4ae85d104d223ec233849f01a62b94200839c80cb158411381e709ae04cc29d8a9504d223ec276806508ce28e424f80ef02920fa425b8aa5146a019a05dc1670ac215ec50284d70266242c05d80a712ba1bc410b83d3080206f40ed8a988177158426b890b003e15ec502822703ce04cc29d8aa5013a00ec4a28a9502f209a447d84ed08ce2b5406984010c11007e00f892113a224f204ec4d7154a28d401d8179030a23e4006826907962e8c233406780760bc2032c269017500ae651816716161fbc5ef82cb14022e442d88999194600e40118981013a036c60e850914b22f9c0d8897b0c3e019c041835b0af60e24037850d005610e443b88f103ce303c07a840b0e762a942e980a503de0e5c142832b10b21ab40a2402b90de3264410821b163e15fc4bf8d3b1b7a367468881e71466135c099853b1b161a9c5d286770dd632cc6428711020e26042bf8dbd0af6020c6ce8d1103ce135c099853b1b1600ec0bc802b105e298467d85c90c06019453f4107954a33ec2a0847914c2041c2e48c150056327c3b886630086270c3cf41078c0a180c032821e80df23c4393861f1302303c099853b0a4e1194037856712a21ac436688730eba191464e895710b217b40a486e718a224bc2cc810581ea174a06dc02316d5019e4c0897b02de019c10d86b101b621dc2158bff144e041206dc98112f6036c4bf410592fe1854425810703ca176a033c981181e04cc29d80f500ce28141c48105085627bc0938a4f05a208da04ec0231302328c4bb806d12ee008c4c08c0f1946046407a809d02d2058621c850d0e76174c0b04169804605464c0853b09f9051626b813312161dc4628846705920b641f1406f826614ec037838518b904666518023130228044bb8c0f09ae04cc29d81e701ea0274502857b0232025e2158127092e119411b873b012e0acc47c803f009623f411a849308d20cca08ccca3004626045008977007204cc07a809d140a303c26b88f1020a00be1138247046e1cec04b80a309be12dc04d81c5005e052418a8466820b23c43b0897b01ea25fc06ecc0f09ae04cc30980db10ee10e455288590e76025c35681011216041406b40db8c26317413780d702010276011807792ee019e4c0835b00cd01b607a8c5280cf260429d8521087210dc2aa402380ce25fc6518023140234ec58587ef17be01dc60e82cb0dd2266428484d703622e445f3897b0c3e28cc13f8219028e159403684d7026625ec30f86d111da1ac435788fd147a13e401d8bcd0bd6125c2ac406d97e608c45fd886f163a1fec04e81cd0bd607240b1803b00da27b405089110405027667d8ca919621a0c3fa8d0504622c7c5f98565028e051403680a7040e02746de8cfb1952036410c87ef17be05ac60e85d9182616240998b9112f6126c6c586a7137e14f429d842b02ce06ca04ec4d708522c141c3406d821209fc26b8121046e28d448582428093179c1d74023994606044bd84d7036200e44bf8d3b00ee32a458587ef17be) (q (ReplayFast.packedGroup 6 0xb2c526816b0c4a086406b896d1102304c4b980d903b62d741108d1908e62abc52a800d135e30540748337118e098a074cca30231003620382a30dda00dc10c8b0b0fde2f7c1658a4d17e6035c4b688811a22328c011830b1b3a13bc0af81090aca030c141805302c60c6400683d71335011600f8ca9008a33ec01b802312fe25ec0e18d1116161fbc5ef82cb149a05ac312821917e6035c4b688811826328c69d82a3183a2c7406c81db0816009c1ed80550dda08c46ce82470d3e2e4407480370d3e2e4460e821917e62f7c58580f796ba1a9c07b40e984420c2c68c8d251a4e26bc60a8473105623e42998aaf14aa083c19b88c70d4e26fc21d80e9078a01ac6008c17089e019a022c01f12f632a458f8977080e0a8c69d8045135e305467d8037004625fc0e18d1116161fbc5ef82cb149a05ac312821917e62c7c4bb8a3302d225b44408c131946307458e80d903b61a7c56c8b91059226fc11088cd118e11cc19b878314aa0466088820e808b307467d803704322c2c3f78bdf059629345f98a3302d225b44408b1d01b2008c4bf81c31a2226140b586251826076c5578a550b6a1a7c56c8b91059226fc110804482272c2c43780b70bcd02c60588ca282233674277815f050625aa058c20f1b3a065a047c0b10185011646688c7153e2a4c17f401f99460114047801f0aee15ec05a80371946008c430876111e2072c2b0895f169e0c544b08149100a28e4443859e803f007c47b40d7961616c415980b797221a5c5d240b580aa0a8c12381cb0ac20fac0c989451422185c27186bf00d5023e00f804512f632a460e8cfb16161fbc01b8bdf059629340b5862504322fcc4bb8a33163e05a44b68881182625fc369807501b20f5469d869f172204645ae82210d222abc52a810f04e101d65ef8b0b12ee28cc58f816912da204a034ca9f021d007e4bf8045006e008c4bd8c1f00ea32a44308ca3128e01a420782a3048e072c2b089451422007c27a86cf16fd01d653586d90c4d01a64bf897700d232fc15186ed16161fbc01b8bdf059629340b5862504322fcc5198b1f02d225b44408c130da6072c69d8cfb1946008c2da8561080e007c60e8b1d01b20f540c989b3037e32543488aaf14aa1a7c5c8811916ba30fc4668a9f099e1a9c5d282d7097e09741058487043636c41218d9d02be203a034c03702ea008a022c97b006e072c651802310c215841ad801f008a091c3bc86f704620fac5a786fd0a6e012c0a4828500d223c403a8037004625fc4938c1f10c223c434f88a114e6165c13782550d4e1ab43354075914222c404785770af6017401f81ad00ea044457284e309a2192a022ccfb1a2232a458587ef006e2f7c1658a4d02d6189410c8bf3163e25dc519816912da22046098ad9009225cc06c81db174a035c4bd8d3b19461a7c60e8b91008a26fc11088cd118e11cc05b83370225023e04780b480d3102c1ad81cb054608b41d8806882272954087c2dd02071a2c6ce40d7839615841ad897b19f62b6406b850b0a2a15dc2bd8c1d021d035e56c897b19f63444654803704322c2c3f78bdf059629345f98b1f12ee28cc0b4896d110201244b980d9183a2d741108d1908e605ac3128c1303b634ec5578a5506b60a8c20383b1064e328c11681cb0ac2007c01181950206231c19b80d71526349469383b509ae04cc29d8993042206cc2278a2d0225043e20382a31a2232a401b821916161fbc5ef82cb149a2fcc58f8977146605a44b68881009225cc06c8b5d04423464239816b0c4a304c0ed8d3b155e2954651801f0046040c0ca88c7066e07745498d251a4e0ed426b81330422160451684e3021e0a3460b84571911077601b80230b6a133c2038ca3097e097410584870436062e6d882431b3a057c14182c71399044e271828c820732a44df80db8d3e2e4206bc5b5099e12fc43d82de817b33ec4bf8b0b12ee2c7c51982d6816f34443f9828b0f0500de4bd8037130202f4051c6c901c101ae190803f0dbd00de4bd806b052a02f401b8bcf12fe184c120897701ea103c02a810100060772035c037048225dc4bd80bd179e25fc30981010006028a01bc97b0d6225ec357803712f602dc30f82951946015403540b7817a25fc4bd8037016e035c0018ca300aa103c15186dd1492088c39d866907be1ce2051c055048e103c151822701ea1cec11b80fb07be028c081873881af2814258840f0546180438986c5107a255411f818118661c3412980ab00a225e426b86ad049a2a9402a82271206110c07c80fb1432034e0c18112816f02f44bf8037054625ec49280b700062e0a05bc97b107a25ec05e897f096200dc38986c5047e0604386825300a22a944bf80b706b614a205bc97f0c0202dc05e4051881e033402840b7864e201c568403785461bb405e897b12fe24943698cfb183a34ec58587ef12ee2c7c5198b8f02d216846478c8b0a120c5c2bd857715b225e45d282fb1042034c258823f013232a406c83d5006e32fc4d98c950d222abc52a80d7183a2c2c3f78b1f12ee28cc0b48c8f0a1233ec4bd861f062e2b644bc8ba505f602f44bf8b8f0e26034c04c8ca901b21b4c37682a30b4215ec2bb84b1047e00dc65f89b3192a1a44645882107aa34ec5578a55140a1da45f989250c0224ec0c5874d07ee20e4194881f065634ec5c881b1126a) (ReplayFast.packedGroup 6 0x2dea013cca3001a25ec34f8b0515b200e4123816500aa1cc407a850303561cdc0138033026615e425c80691802072448a403992f6328c04f8023006e25fc07986ed19f62b645d28bf3161625ec651809f17be086460e8977146625fc006869f03622c7c5c882bf192a1fbc1658a4d0a120acc4b68b1d00922d7410f810d1a223464240816b0bc620840ed8d3b155e29542658b0502ca076401182ad006e32a432088c7066e048c0998bbb00f2003434f84cb02ca187c4d78c15193e23e41e78663007101e654984bf008a367403c8429018615e44e6803b08ae12543a2406980aa0034275840b048e07641568209063209d413d8105038100ce00682ad0066069400640458486215c155848708a609dc57540398db61b8201bc307001b0a8c00680e8806b2dec4bd400d801a328c01a802b804200640e582470ac202a454b400d808a328c006897712f61c9c30f897f007200ac20380350502003401b8023050631545be8059064607844ef8157097500ae6ce8a010055011650086ed12fe00e465f8b0b12ee28cc58f81690fde00dc5ef82cb12f6307452c8829133214246888ca3001a1c9c30f8023075233ec69d803517120a045c8886f020e037c0ed8ad9174a0b240348c970b6632543318d1909022abc52a80451b3a0b7405a88370396147a022c35b080e0a0c2ae8c550722016432e4039806a0a0400680370046101c1ad897b0072157404d800d12ee00d4140803905062f3c27787270c3e006401b802307360e440558b970eae22b42c283230f4222d418c403992ee187c00681b9035e23c401b802310c205744168b970bda093c3d387ab0f5e211c37188d31156083446a879f03be0a2201aca010072260402280f1194601544bd810912fe00dc0c980f5001a184c1ad8023062600d42b080b101ee2604189803509ae14ec1ad80b109c20b4422a8178821300dc011800d01da25fa07bc2d10b06122c60c40f1807226042b08039008a328c07a898106b60c4c1c480b1006a07bc1688a7c8163260429d8313154a03c2007cc1f001d01a63f78bdf059605a44cc85091a7601a43438c9680d3037c4c28aaf14aa325468c8068808b25fc20380451b3a0a0c07b8977001a02c430a8953006e008c016c861194631544078b7d12f6016413c83230e4e187c3b483050cae2b0c422880d1002198c48984bb0d0a229c4748931021223544f1802d0439042637f828e81ef02c40068977006e008c0a2897b0c3e30140b781af0f4612ec4bf40b1816203a6006897b0b1902d66888a9f066e26bc60a88c7037e1462058c35b008a36742ae8977001a00dc011807590c20a0c2038af709160e44055897b0c3e328c39384ef16fe25ac18c88f102b216640dc8287116a198c3328667172e1e9c3d589130d0a234c11788a6808b2804022802b816232fc03a897f0dda25dc3698cfb161628cc58f803717be2e44204800d0fde0b2c0b4899902d634ec56c8b030cee11fc2f188210f2e037c0e2897b183a0b240158c950d222abc52a82dd153e233438d8562816300dc006802312fe026a03ac037004600344bf818512f500ae5858b9110de00dc58f8977146600ac058404594022c2c5c8886f1a7600e467d897f0dda34443f7803717be0b2c58f8977146605a44cc816b12f630742848349005620840228cbf01be076c5e78075130a2abc52a82dd153e346464a80b1992e1a9c1644075880e003401b802310c2349469389af14e2305c418848b101e2dfc0aa804d050a306461c404596161fbc01b8bdf05962c7c4bb8a3302d2266460e850902d60d245c8886f0056208468880231946011c3538ca90592036411081db1a3212045578a5505ba2a7c1c48c16807300dc006897f183e008c493800f98fe25ea006cca30072091c4bf800d106e003c4c0803700461d4449385d712f6104c01382a300aa160c18788f3183209ec0a082d3131100e65008cfb001e00dc011897f194625ec0e18d1116161fbc5ef82cb149a05ac10c8bf3163e25dc519816912da22042f1800d008e311c65f86a7009225cc06f81db0dda2e940d88d3b1722318c64b8c951a3212045578a5500720cdc4638c1d118100e60078037004625fc0e1800d008e02c2007c0371946003c0068023008e007a007c97b0d3e33ec0068037004625ec02386ed197e2fcc651897f12ee01d40d88c1d17be044c3fd8c97192a086458587ef0596293458f8a3302d225b444080df02d6178c6238797061a1a9c5d28d3b172223044668481155e295405a8d11001e328c124803703ce34ec006802312f6011c15181cb12fe1d4441b8cfb1a22064c203835b118e07e419b810f0072307c49385d7058a0114193850b0172174450f8582801f003c46384f5066e160c08785f7007102d63588be10da62a9c034404585c20b6c16982e304aa063c3b8401f87a2079c05a400f8546072c1b3400d983a00dc011801f130225ec651897f124e003412380a901ae32a469d82311b3a003c60b84d70089035e09d84df0406073463540458d3e0b52007ccfb006e008c4bf81c31a222c2c3f78bdf059629340b5862504322fcc06b896d1102304c58e80d903b61a7c5c88985155e29541078a9f1a32088407b400d803e01146548d3b12f6307401b80230d3e2e444bb897f03862c7c5ef8b0b17e6044c519800f080e0a8c67d8d110fde)))) (q (q (ReplayFast.packedGroup 6 0x9b429c846a8593231c13b41f38ba2091404881f2858f01f41a3837a82d31c0c0b481091661087610e819a825304a4231407186e201c41bc419f94a2067a0daca510369068652881a0858b14e4215846a858714bc29a8ad4852707c40f6823d012a18b2059c0b308d508e648482130c2d03161498adf018a2f120f5c26b08c1024e049823903d627740f4405787da09b402b42bf8686101c15cc2a305710af6393861f0cb10ae61f683e4811325dc4258088856f0ddc4d883788487090c428425b84b6214215ac25b109104360868bc4852703145e342639a92098a0abc157046e1cac1494231856a0d3411841c18a9a0702117c441045d088e1fd82228567056c44842ab9a8e098a14ec1df046d0a6e49c876c8533090c4244185830a063c2e642979a5e066e5298d43033509de4678276845f0d5413082a1045d0a4e13d834503bd0a3e17589e905d10a364f48374821f25e408789a7034503f612380fc841f218c107428b81220dd2107c94709ee246207bc34504c2083c07b428984ce0bba13ec979027a06a408740f18b522e944bc8b91036203c4531408d8dea0232121c243108509de4fe82430ef5066e121841482b716a40ad40458b52260c022819b199104362d4810c84e316a40784179808a16a40bc40c58b5203120d2c045130616a40d28d14833f16a44c18045033d06d602285a9130606d20d9c5a9008a06ca0cbc5a9008a065a0d0c0450b52260c0d08cee835701142d481aa833316a40228198831f16a4022818e830b16a4022818482d316a40228168821316a40228108832b16a4022819517f909be0058808836f16a44c18045036d057e37a815e82b31bd40ac42638486161a12dc2430f69095e13683ed06860dc212ac9810da2252c3b3421d99fa027c10e415d89fe05345034113880e0d0c1c8400b8b5205744ff810d0015011608980430089090e6a883ff1a9d05ee0d4817a84630994117c27d04b502264bb86150111088e269854705210876682816b9a3234ba084c109052605aa10dc3bf0489085e13583a106f1083e4d88376841704cc26b826d0232282c230420984c2096a0bdc12f02f507be01d81be83bf099412d41dd835206b403e41c181260dc20dfc26d09ae0b9a0dccd33013d06de0d28d1a836b066c66141b3832a2fda0c7c18f17a505e60bc8bae835705e45d441a58fb61f340d0c6b9033f1a240cdc34b08fa117c0ccc7c70f8a065e3e181958f821ef40c7c66d030b11c40bcc1690849042608487f882d704241f841698212111a046c7e5011905662c7815882bf1f940ac400b80162f2a0aec00b179104263fb810915f903160628bb2821b03145d8400b818a002c5da40f181e22e62062c15d0d3211dc23780c5021a2d920aec0f11739056e0788b9a811b37c404641599bde02320a9cded02a505366f58152808b2a34022411395160112078c40508ea031421e40458832196c022833c81d3084c09680f101d1023e0478980821f06844bc40c5887e031459f8293166a2cdc5a0866916422c94587810f0e0503160a6811316422c7c0ac8113163e0534062810f16222be420c865b008a1d0a0accb0b161e066408740c99a4a03246934157856e0af411b4155868601f41bd411382262ca2046c08d1bf1054e0468df6829b044c5954045808a2b2a03fc25306a201fa0a5c07d02830d0c1f68378823309b42a68462820f09b429c8462820b0e8c1cf898a801704643508297053a04345b382c3020e002c08286a8820f108c14981070d4904665d08b9f05321a6c086c4450232044c597810d020e2c6208ccb450d2a044e0868b1516260cfc087c10915f5043608481051601042620e868f0536011456641078842041620f866f008a105a03fc08b00fd03de1a2826106f100de4bc819b006e067a077c2ef00ae11ac23180ef01660912078c9b103e103a6109812d03e5037e0f689ab03e1023e1a3808e81932094411824e818715341b840bd89ee243205ac54303e1027e69283a71a4d023e29c8522811b37cc2a78df4811325dc3298a230ca901f61d283a1048901ee4a3898080f30d441a6823680d30d5c1aa82368093022411b4045958e2b2404a40078c32001a000c257000100160ad8004807b054c0024037829a0012019c14b000900c603e8000804f01ec000402380620002006cca3001a008c019897f0faa00f40138023057225ec34f84c702461f540348036804f009c4fc804901420112034cb5106de10cc0c14045839a1ad42f54027804604cc11c89f9008a07345e640238046009c034897e807b00f4438898080d300f40e14049807a2aaa01bc8f9006d0116046821503d100f6183800d801a00e66518a01146d00de11c81650bca00f2019c0370065008e0198022806f0fd44bd403392f600dc4c080a3004f00dc4bf897b16f600340138ca30066104c02a84eb188a0a9453d8899048e0704054824701ea17ac5c38141020900ce500803712fe00d40998ca3001a048c4bf897b006e34440138cbf19f625dc5198b1f16161fbc0b48c03172206d443781b1036e08645f980c9183a2c7406f86ed013e2f7c3fd8c97192a3464239879718ea178c62382070c3e059427582a51132132c69d8193155e295456c8ba51182231c19b808f1b3a238c02280bd152632a44d78c9f106e23e436d884c804f25fc013897b006e) (q (ReplayFast.packedGroup 6 0x101c27782830091043e6ce810e859333f404f82c885b72c7c0d941878f521ec4469417f855a0b6a024cab1009100560bf818680270d1c00a843700250b3e08689c485970fb416740b38a72135c13683ed072601c415180b309160b2c01f82f0873704742ba4399891a279a1bec40f06010aa61548208845f08bc4c4434587da09b403883930083015c54382ec80630d3c1f6826d0a72010401881be80e309b429c8070859f09b429c839300e20df202dc05b14290186167831d00c106e665f8cb319261c4466385751a3a21040dc8344849710dc12542db86860b6a1cbc73b06c504a621c8128822b04540da439384da14e41bc439184da14e41b8438b8a7e04921a2c2990556043a052ccb1068901fe052807e84ab26043ee8254870f05a4518433f842a0cfa0b4c169040214ac4ed836e86fb0df447c401b880e006c13a804885f7101c15182fa8127153404941ad835a06a4172432f865e2932187c36f194102d64c58ae501690b2e16580b314d1042608482010a56276c187426f84de31021bbc00b065e31f21a4c37712f105e61c58178868b2aa466640c5818a2faa197c0c517d9002e062800a830b061444a42b3830a225a0cbc18517d105a60b482b282b705a40ad410982120aca009c013065d05760ae8196862715841c3416d8d4625ea086c0cb02d903c63e88312809f2e9408680f1068a30741a4850918f2013c63b438b8212056a1a2c00b18d909ee1a2827a870f159c168416d86a205b20efc47b03bd0c06151830084f309e40fb43858a2a146c1ee41478686099a07ec97909de051c07e824700aa28320e0c3fd038103f64bc805509de03f2061c08b01850df61de83b915a90a462a5823b07de0a42043c095010d043e541810e85831b6416043378eee0cda1bdc5510a7e09da092c07d024a09121bbc4b503df15841a382e2819303240f7436f82d2223207ec979028e03f21b4c28510b101261a18048867b2f7c10c819886532e944bc8b91065109ee13d820885871a144578861113d018616180608063010c19e402584da283c012803100c60dc2194c1b106510c5633185bb06790b9620382e482ef135c0bb428d80fa0a320bbc17b03ba01f401f8176834317d4316404187fa01040df40af974e0682002c005015e26a2132c26d0281092e1328802842f0d0c10b41078a72041c13688b108d9013e18a804e821f369442a810e82af00ec0ab419d92f2092c4bc84f300aa106c188848b000a02bc0ce436388160bea18cc9810a7210ac18c435f86860d520cdc19b013e34ba1abc2450bba0d8a18bc61f16c60d5a082c4a10209063e2a6835e80670c5c0198460821b04345db80c504e227620aec18f02b9008e0e480228347068c4bc433790ca0cda10dc9810ed628fc3a041ef843634920a7c3ed03dd0496048828c817b04940a78981128e02f2133c26707420ada024c07d0731008e053807e800300040118048804f018c01380b886cf04cc26b811881930a0406443658a9a09942ef436384d613520f5cc5103d609121aec21506b9086e69389af04350d86130873a838309b40e042918af20a421afc09103d90d7604881e8851715141e0828a86af0a541f1435581220e941ba406180e201841bc434b891608a419fc09101710cf63cf86350c5e02541ff837085a70c8416943378e9629b216bc67305ad068e0d4813b034503be03880ee866725e40b284eb16190c6618c8980865f09841538c72851b0a341b941958bba04fe12285d1027d05760b4815b175a08045f481950e9e0ca2087cdb5007b1ee40ae40078bfa001c3184033806600f4087432b80fa07745aa432982d2056c5d68201111a16743608bdf032f065c57f43198abe1382059c0b308c50c4e4328312862f02bc002810e81d703ac2e84315821221a213bc9810da2252416841a5834a09da08ac115166d098e697826286271d34536430f82122232185c34f05b70fb416d408992ee172c3998088860b2f7c115c197045504360868bd8818b03145ec42eb90ca302a15ec2bd12ed0a6e1d285650686101c05082830739096638e829a846310b411841b3836619e20eac25903ed05b6045816c83a7074c0ea8a34853720e414d42d785ae0baa180c34f022d06ce0d988b685730d3c15c416b82d6098a078c0f117ad0bfe4198738833f25e45d281b1033d0bee1a1811787da0f8a08acb35022a045a174c7510cf6224a169c03f05a50b9e4bc8ba50362065a144c09102a901860308a8683a30c6c14441cf839e145c0e84007800e1ffa172c34305c701f430641538f6e054c2b842e180761dc208bc117131507460e8851318e608da0ccc1990cf106d60da8c42827f04fc28241a19436068431842df836a2f8a13bc277013d05360a68570830b2db43818184808b2db43818a51008905e63818178834b2b743818b6d14a206920dac70316da06d20d9c70316da06ca0cbc70316da065a0d5c703035506663818b6d0331063e3818b6d031d04263818108832b2db4381819484df2db4137400b96da002c5ed41b795ba2db43818a51036d0b5e5d582d705dd0b76316829507b50b6e1ee89c107c90b5e1ff8b5a83430ffc173419f96da2b74381819f11862dd40d0415d8b5605640ae413d827a124216ac9f505c90b4e26b82e485a32604438876a804b09b4552802505cd07ce07481f28597) (ReplayFast.packedGroup 6 0x1f4c0dd84d7039a084411d84a50ba20354262810882872c2c0ad81690b49042609983ed0fda05e40df40d5839a20dc3618292816b328c15183ed0466153426b8133016a328c06180d505460fb411984d70a9a04cc13684610476042205ac35d02861534099835d05460fb411984d704da1184010849f04d61c241a98403081a0f3437782230169050e1228a0102ce05ea05ac211016904262a6826d0326052c12b8141094e04ec25081d7073e0e0c483823881ab25ec08a89808187017c651853b0266135c60780c3140225ec30f82a303ce04240e5822702c6280408481cb026614ec1088ca3028603520b1c40703260d6c2b0822d03f2063441b87e10de2174405382930c65050e0618ca300be25ec30f8d3b17c21b4c3768cbf1616056c5ef80c514022e440b48c1d04de20a44cc8509021208645f38bf317f62c743cb881b044e072c0a18dbd0546303c0d881330a7628cc6ce8d8b06b61a9c5d2836f0ff6324c55d883505320f9c47f817310a604f424381170f7236d45b082ab0d22341c16f8397163d04260b18ca300be139406181e70546135c29d826d057e0fb40a7810905da15ec11480b882c7328c02f897b0c3e28041c480c3106e13940f384d7026614ec203819306b6158c11685d103f20a4c2d340c399460d1c50084d70a760a8c1f680c304ca08cc0b1803b06550676144824482f3010c1494137868615341aa82170489045636880e081ff153404883a506860dca02fcca301fe017c4c0853b12ee0d0c1c7407397be2c8403940c3816609b41f680c315490426045836d149501ce0848be71891017e651897700aa04dc123897b0546103c02f8977026e04341f6854d04da251c20782a304ea25ec4388dbd1616056c5ef80c5149a2fcc6518cbf1b16002c3538ba50be22f9c5fd89f70bc6311c09981b109ae0d9c07a869f046611845528b9106de307440987fb0f2e08946498cb304e634ec03981cd17aa02f43ef810080e706c40998ba50a9a25dc123821900aa2c846ce8cbf17be01cc10a864f033a05e407484a1094e341c11d811484eb328c4bb805509d6048c20780f5188a03ea09bcca302ce328c4bb8247194625ec26b813716f609b413b8551026611845008ad911ce00140a54049881e0122138c14f04a109ae47d826b06f1008e26b813304da15341f68367029e008c2308bbd004e1caa011c367029e008c395425184da0fb41b380c30e55002e062800a84670c84119415f90ae26dc0af424b87da030a10ac279042908ce01f82f083d7153409984d704da118425683ed05a6055404881ea8417153410542258dda206a02ec05d05d908566d68adb089a080610a818e83ff198450d41fd825628d2061c351018507560ad8386830b344404f8184838336b40fb844900ad06e61288a3c830b20bc0c2415f82b2057a0d5c539058d061614c8184832f13bc13e4179813e20d434882b502f1057e0af84868313045c243407d836201f20c2c98502f3214c155815916c2121c6da815f8f720532005c00b046505666f3815e829b379c0a6413d9bd2057a09acde902b1045e6f4814c8037008400d410f869a0aa2063c0c70309039e2648290819f0a8413d40c782d2065a050c0c70026260443886c9124a251c57181c080fb05e410040498546045a009c0a100921b243898013055a0d0c1f683170e7e1c34009824d0d92059403e40a180260f0a047c15b175a247c0d581fc80fb09b40a183a10886013c0a585670aa20b42027c343080e0ccc22182e28093004c4c0835b08621e2a01ec365059d004e34f81350d4e01f44c0804f0ac2004c027809f1a2233f460e8b9104e22c2c0b482f313960cbc284837703622e941b780cf104216244178bf300fa260402783470ac202845198b0b172237a409e81670496089c69d8ba5013e33f40d88dbd1a22023c0238cbf0f2e313c68e8d330556096c01e842b139a1264024403d9b3a214c01e8db51b4a043c0238c9303662c7c17d80e71491043e10e8a5c811f34ec5d283470ac2028404f81b11a22362c14c810f055634cc68e854119660c4c16d401385f60a8c1f684d7002600940a78905011d04f630f81d50449043e6c5810f09de2ac409e404f80fa2604203835b031201f44c080c7009e06e20fdc3090b4506e617989cb0c3e1c4c15181b900fa0eca0dcc4d70c02187c389848b05ae0d62027c04f00fa26041ad84070313158417981fa809f013c09ac7d500fa0cc2027c16705e6187c41b8713123618044b48a1b0cd22eac353807d13020d6c2038561026a30745c8827106922c2c0b4832f0a120bcc353804f03622e941b780cf104201f44c0861f106e1c4c48d860112d2089c2c58a7914661d6c5f98d3b1bd236f46c581b9048e244458f86c703fe06cc2d08003196632140c4839483730bcc30f87130c02286c3348bab0d4e01f44c0835b080e158422184d7091607d45bc8275032609a46468357067506262038d11037206221abc8f105e6187c38986011756136403e89810ac21dc40d6434993960bce03e82f2827b14e427782830aba10ac1ab85dd02790c4e26b82a307da14e4125826d0252262203fc0cb00fd028605083a514fd01f60b383a1073a0d0c20386c90d5e1a9c358844306920b8c03e85c50626154413243a1854600fc19083ed05e309b426b82f0873b091c5b88bc08093))) (q (q (ReplayFast.packedGroup 6 0x87c1d681db130a0aac12d885301be121c0a6825d11c60a5c04e410b9b3a2d8408540eb8b2616f40758117090d04ae2f082ea822f045c17b4121813e0f5208fc2ab004a047208dc979174a046a08ec8e310ae03ac243811705b1046e0d883048217042c12e8188808b05741158cb3008904660ad85f103a9042e6da813481df36f40a940eb9b7a04f206fcdbd02b102366de808c81bb206c41740d5917215d2068c8b91a0d030e08e8d06817f037c14940bb8576260205cc40f057101fe07a807f046d02d63c9878d0c5902b62588180814f051c092408b81160724004409793021f744368764810f0abc0a7407d80fa075201ec97908160a0c2778055054625ac0b38196806704cc26b854d04da09fc01983ed04ca03fc090814703ba00f4485813e810b09341238b71185501ce4bc8ba500e5020e49486af041d0206688809f130901de5858977163e28cc159407383620c3a037cd11059101964c080650ecd01b60ca817103e50196522876280bf1f7419b402f8bf607fa014cd11013e05aa012c8cd0335008e04f8690801302e41ba80eb06e1000600089810396328c00089811402008c50280090a7623fc05d8029194600044c08a0100121a2c4788065004700045b540099402328c0148001130200244bd861f0e4e020c1c4806f11e221dc26b81330d6200941c4808311e225ec26b8133007623f44a886cd0045009655282530202008e3ae8859004900460f38c0f09ae00cc00882cb02420b82004c0011302328c4bb806d12ee00044c08c0f1946008c07a800902c200040a84023994600044c08a0112ee303c26b81330a76079c07a8009140a15ec04b8ca3000226045008977005204cc07a8009140a303c26b88f1005e23c43b0897b01ea0374008c4d7006609b4525400980ee00061058ca300be25ec26b81b10052000469d800919522c2c0ad8bdf00160314526862504322fcc6ce8d8b0022008c6de8139183a050c34f86a70a122f9c5c88ba518262fec1b78b1d0ff632c43418c850e221fd42f781851b5e07aa011c009055a008a008cca300be25ec008802900020024607835b0d3e097c15f851518ba09a41518561044e072c29d897b0c3e135c0998407071a064400c890b007e24d409088fd03ea0ffc1e580a7047a19a404385d480bf00040088029015900962a6826d07da1184256854d05123142000c00919522c2c0ad8bdf001603140408a4d0c4a08645f9802900be23c4438826d0a9a00cc67e8d9d0022328c03984d712f6187c60e81430a122f9c6098bfb0b122c7406c80250562000451a8a2b025600f4230402580e609b407f88711b7a0fb42a68d8b00ae07040a5813108c22b0469d8185004a0e12039c34309ae01ca040c54d0022328c132897b0c3e04cc0ee810880e70fb4136854d006603bc0fe811880bf002415682708023082c5008ca312ee03d41b384d7026625ec0148085194625dc1b380f5001232a4585815b17be002c0628a01172205a44cc86251b3a21dc26b81330052362c67e82510066153413683431b7a2a94132846101fe30742848c130b12004467e800919522c2c0ad8bdf001603145008b9102d226643128ca30266153460e850918261624014897701ea094447884d704da11841b38033154a36f404f897b1b3a21dc0d88b211b16252456c8c9d0c8a2e943288329060a32c406c86830fea20d46828691056a017c6888d1904c62d840af8d911a760872008cbf3048e02a403980d90022251c1c083830101004669d818503820044000890a81030524101405f9292095415d8100802315346d781f7095a02441464009802200a44bd8ca30d62187c02f88370eea135c099816710e21dcc00484fb0216069c02fc4d702661534136846102ce25ec30f869f007b135c09988e704da15341328257029607741cf83a302ee12840848162806709b412540118052328c4bd801112ee02043ba84d70266153413683ed08c21a7c35389bd02ce239c5dd879d0f36102c1a1813704ca095c0d4817b094e1284019839f0656025436d823b13160b3408f82dc8023328c4bb8123002200f2014c20b1946017c061897b01aa00a401f86e50d3e23f4151803f06422de43348981009a3064438861f09ae08f43cf848f00ad00a62a68029194602d40c980d50ba2101c09981f103d207240e38a010c1e23f401d85eb017e0daa014c54d047a328c02f80c3130221c44bd80d5016a187c01481cd0d1a059c39f891108860b92014c029046a08ec11e8ca30326030c4c0887112f603542e8805f026603440f680950c3e260441b8a1b0526046a068c201130221c44bd873d0ba2135c099824511f204ec4a285050492128425386f904d900a611a823b047a328c0c980c313020a8c438897b01aa1744203805f0c3e135c27581651402081460480291946030c4c0887112f6035439e805f1402064c2e8861f09ae04cc0b981ed012a03420b9c2a300450356651819300be030c4c0897b0c3e0a8c26b813304da15341f6846101fe050412b8233026e23e41d1839f094204240b18a0101a9058e11d81d7120e26e2084ca2911da03560b3817c816b017c061898112f60a8c26b80b501aa0c9402b40d59946030c4c082a310e225ec05a8133128e1f4c0dd8607039a084426b805f0e2a328c0618981054621c44bd80b50266017c30f89470c0e) (ReplayFast.packedGroup 6 0x1ca014c003194600440548343002e03d4086824707da000401481c70bd628d4130804901ee0e9426b80410276019c101844f06fe0822014cca300220d0c4bd810d048e0fb44a28029002e0126031897a8053099c136854d01fe099426b813711f201040258a350d4e10ea00bc0111946005c0f3834f0a7e072c08683ed0dba0fac283807f146a15ec130805c802f000c29f81cb067e328c00882470172005c28785c0802f0d3c1f68049054602e4245851505da26d41b0400585460fb413684d705a60744002401180062f7c5f98b0b172205a44b6821900ee25cc654815b018a2934440801719fa036465181b112ee28cc58f802912f61a9c5d281990442008c00585e31826048469d82ab04b6014c0128c1d0021014e651897b1302187c06f80331b3900de018834f07da34ec0378561064e1454017402980062f7c5f98b0b172205a44b6821900ee25cc654815b018a2934440801719fa03644bd897714662c7c00585e3182634ec0148003002e328c0e5853f03ce0d3c1f6826705460c9c1168052805330745ae82210242008c155825b0062009403440179952000c10c8b0b02b62f7c0628a4d17e62e440b4896d110201dc4b980a50016178c6098ca312f634ec0008017006e00a4369800319520864585815b17be03145268bf3172205a44b6888100ee25cc052897714662c7c00585e31826328c0d8897b1a7630745ae8b4b01aa0c34376806d12ee1da430f800300022184196876110961abc3588101096217dc30889650e0e166442286930cca061c46a893f103a205a036ccbf0e36034401182ab04b600c414b81b70605005e0e18d11013e018c65f81930dda0a8c20389b301ba0e6c60e808116ba0aac38d825b01a2346414b8005002e0182031c9810006000449388610d5e1ac451e87410db2018a01bc003194625ec4bb8029006e0a8c0f3853f03960fb4193822d0326014e28a8044802b078400a879e808b0cfc13684d702660b4c177846d042209142538a2c8053000c65482191616056c5ef80c5149a2fcc5c8816912da220403b8973014a25dc5198b1f0016178c609897b1a76344404f806d013e1584688834f1952000c10c8b0b02b62f7c0628a4d17e62e440b4896d110201dc4b980a5194625ec4bb8a33163e002c2f18c1303620fb469d8001183e1bb40d686a7064e307406e8ba50a2a04c40088045136a033c06a80d1010200a468c825b052e00bc0d28cbf0d5a1abc03182530bee0b0411b80ab00a607ec089406d983a2d745a580d5061a0204155825b00620a5c68c80d100d31a9c0cf406382560402030cca301be0442028cb0b02d2046405b40439a32096c14b8030806f000c0ba8000806303ac081402f800600042da84cf080e328c25f825d011a121c077818a802332a40cf80da800b000c2e883ed01be36740028231010e17aa002c133000a063c036400584da135c16a81be800725ec0018981022e028a001c011048225dc017801112f609044bb834f07da045c00186af0d6230ec002897b022e004419a86b100061abc61d86ad0e4a25e4126824112ee0d3c1f6804701a613d41a082a30172103c01b84cd062215ec030400584da14e426b8129054602cc21b8988800700444bd83350e4a25e4120897701ea1ca438f824d069e0fb408b86ad04da14e426b82a306fa103c02a80cb154a00141a2861300620404094800313110016097800508d900c643086b112f203b43098399023a040446288c90ebe09640578858802325ec008861f12ee00be14a837c802325ec15f8ca3069e0fb408b8227054608cc00882471312000c21b818318b230cc35786ad00a2110c03882448023328c15f857b12f60d3c08b8977005e00c462c86af0d3e0ce4008403192f6045c1a782bf005e01a46c58c1d1616056c58f8977146601f4197850906ee2b645d28ca3011e208415183ed04661bb411384d704da34ec3898ca9010e00c417781bf014a03e433180431b3a0324326869f01060d3c1f682fd05f203ec031408382621c6c5a580d1073606f401182990556214c6c580f9021501a64928515016500be4bb897b19460fb429c826d069e045c389806911b600bc62c8315122602641c883930d3e1ab40f1817680d325ec389811701063074585815b163e25dc519807d065e14241bb8ad9174a328c047882105460fb411986ed09ae09b41a78d3b195200c417781bf014a1984331832300860324034826d05460fb426b82ef010e328c113897b069e045c17e82f901c6018a034ccbf13660e6c0de869f0d5a04c438d80d100460aac12180690d621abc4898861127629e425d80f10fd619f4462889280d333f41a2811f08863674042831880c70c040348063072103ee35886af04da12c453c87eb0efa04041298c6481f309b41a7831908560b140e981df1209038e35886af171e038a041c6b1010503c607889548133218449d8b8f05d20262069c86112f61c4c6378787091e06842c140838d92020a057c5ad05fe15ba028ca050962103c15186010e261b1441e8955047e0604619870d04a602ac028897909ae1ab41268aa500aa089c481844301f203ec05780d282632fcc5c881b10365023e5f9808e823b1abc078823e822f25ec0098bce80d32a941538069053903ae08e80ea81bf238c42b80df090e053414f40eb9b1603aa04ec5b51302)) (q (ReplayFast.packedGroup 6 0x3c00f401b8002005400380110042006c0804011802201ea009c0110025009600880968037004400d402380220192010c011017500660088018803f004410d401d8022070a007c011001d005e0088016802b004400a4019803202f200dc05f1301006643c8980802f1f7c4c0401590c62602009c00703860002008c307000600e2007c4fb1301002e0998092801300240024001800a0002004c0a112f500164bd80051302028c003ca010006001c65184eb054a226417d819312f607642e880130a9a009c004812302ad0026136854d07da000c0738165000e13ac1528899181a0bc447e815503ae0d2a003ca011946000c0b284cb160a25ec0028981055a0d0c1f68317002600044318009000e1b5c0b6868d009e0b9412689510bc9001e4bd8ca3002600040028981124e000c15f857900360ab41f681d9097203cc067800700150026651800302ca132c58282bf0af20764004400b8a9a0112004c3ed04da1534099813702822eec0828066800f26040e685eb03722212002c30700070a8c002800b1302000c4bd81148007004469d800b1302001c5c48021003a001400180011616056c5ef80c51a220d8c04f8ca3183a25ec56c8a0100a20ea40078ba5172226641378cfd16420dbc284800910421bb401e8d9d013a0c1459a80e50e1500464bb800b1302001c651800f12f5002e0058007194600aa007c61f00420074002812d11f20422005c00312ee25ec30f834f0a7e001c010801d000a00040968ca311f20424033844f11fd002602d8c90800f001c00489811946002c1a783ed024e08ba005c00715b225e402a800913020c2c2bd837d01960334001853f07da102c0f3800500022184136813309ae08cc0588aa510fe073c0d58567125e041c1a58091029230642c8800a80132804002800907da0d0c0a3897b15b20dec4bc8389024900260018001124e001400740078012004400a80071b3a101c00b8407000e3674141801512ee0014004861512a6000c000802c802f14fc1f6897b06be203c5e7401580120014044897912ee212c0018001028a18541ad897b0e4e187c602816f035e0af45cb88b50f4619a414384bb00d60e2a004ca01001226044bb80071b3a0014651897b0c3e2dec019400986b6001c6ce855d12ee0014001800100e9001e5008007001200464bd8981000a0452004c00712f60024008834f07da14fc00b86a7179e064c203857b03ce0fb40e580030a7e0d2c5be82850506005427a8899048a024413682c6802f08cc05340158006000400289530586184c4bb87270c2a187c422876910c2160c42c88ad041a17b400a401187da0c9a005c80f06d22dfa004c0070006000400480470021002600280030002026a003ca010012001c4bb8a33163e000c5858ad906522e4467e8d111616056c0018bdf018a2c7c4bb8a3300fa266400580c705ce11fc2f188210dda027c0008d3b013a307408d401187da135c02b81368013001c0028034800f0fb42038010800b2804001800110c225ec00280071302005c651800312f600040028047000e2604353800901fa367412382191616056c5ef80c5149a2fcc5c8816912da2204039897305461bb400585e3188e0fb469d8d110036027c0548c1d16ba027467e892701ae09b42a6823303390026001897b0002001443080071302002400bc94700be02ec08040099946000c4bd8001000a011c65f82191616056c5ef80c5149a2fcc5c8816912da220400386a700e625cc3cb86ed12ee28cc5d281b1163e0cf464b839b0546002c2f18c471a76344400d8081013e101c0f282ab183a096c0da80c31a320a5c06f806105363672003cca3000600040028047003e001c651800312f600040028047197e0864585815b17be03145268bf3172205a44b68881183a2c743cb86ed00ee2d7464b839b12ee187c5198b1f0546002c2f18c47036234ec43086a70d622e940da80c300460aac0048017009a01ac1908669013e315460c81c51b3a31bc247858304b61abc08f87770f0e18bc3088cfd0e0a02b200bc00300022c2c0ad8bdf018a2934005821917e62e440b4896d1102178c651897b000a011c62386ed197e307458e879700ee2d7464b839b000e2c7c4bb8a3303621a9c5d281b50186002469d80230556187c0e5853f067e005c14080e9042604b411e81ed012a02d450d86630cc2032425d81c519fa096c0128030802f064c12240099a76008c1558d11013e081c0214007800625ec000800512ee187c1a7853f03960fb4358800700be2a9c27d83a1001202546128100800f34ec651800312f600040028047197e0864585815b17be03145268bf3172205a44b68881183a2c743cb86ed00ee2d7464b839b163e25dc51981b10d4e2e940da80c300460aac30f834f0a7e072c151800b0bc6311c1f688611a22158404f82f5080e081c68c851504b60a5c0178037034a307c49388370ea204cc0088281003203a410986f1047a07b405f80ab109a001c04a8a91049e1d1c1608100802308cc0f7400592f6005c0028011039a0382008c0031946000400b80050386004412383ed128a09b41698136800b000c01482191616056c5ef80c5149a2fcc5c8816912da22046548cbf168e1bb44bd80170016178c6098d3b1a22027c06e8c1d163a26cc1cd80810556096c00282971a32030c38d8b5d0d4e) (ReplayFast.packedGroup 3 0x1994600240058ad912f200044bb80f50006001425e84b9096615f42bc801307da043412389b5034619ac11b807904c2043c15b80c1048a0a2c1dd8ad50a050016001800112ee05fa000c001000e004400281cd0032008c4bd8017020100164bd80050aa21ac40074005800e000c4bd82ad0996000415f801d15b225e4002801507da12e400d89b505da0a3c130803f007608dc1a8808a802b000c0738001000e001419f897b0c3e000c56c897902ca005400884eb06360c7418f848b11f20a040d180670b4609341238907116201640f0849d0eb2232c452400f800200540038011004a))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 6, ReplayFast.get4 done.1 0] = [0x4000880040000000000080020000000000000200890a00004a0200000000000, 0x40008800400000000000800200000000000002008a0a00004a0200000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4000880040000000000080020000000000000200890a00004a0200000000000, 0x40008800400000000000800200000000000002008a0a00004a0200000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 6
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880040000000000080020000000000000200890a00004a0200000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4000880040000000000080020000000000000200890a00004a0200000000000 (by simp)
  refine peel_all [45, 53, 55, 58, 77, 79, 84, 87, 91, 101, 157, 171, 218, 231, 235, 250] 0x4000880040000000000080020000000000000200890a00004a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008800400000000000800200000000000002008a0a00004a0200000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008800400000000000800200000000000002008a0a00004a0200000000000 (by simp)
  refine peel_all [45, 53, 55, 58, 77, 79, 85, 87, 91, 101, 157, 171, 218, 231, 235, 250] 0x40008800400000000000800200000000000002008a0a00004a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
