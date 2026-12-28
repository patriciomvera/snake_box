import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3545a875)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x159eac292))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xf25dd256)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xb7d68236)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13a8c4)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x720dc1a833)) (.fork (leaf 0x13623c45883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x133836)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x124818)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x13de744e6)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x79072)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xffdf83ee)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xc7d8830e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xea19431845) (leaf 0x13365f4bc)) (leaf 0x1be36c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x17a2ec568ab)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13683c)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xe3dc037e)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x14968b288)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 18 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 2 2 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 37 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ea1d432855) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12e8ac)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc0d7a2f2)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13c8c8)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xea1cc32863)) (.fork (leaf 0x1a224447889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x110e1a268)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xdd5b3364)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x143856)) (leaf 0x3e8770ec1d63886506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xda1341680d)) (.fork (leaf 0x2022043c871) (leaf 0x1508f0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x105e04262)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x122814)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13866927e)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de3ac738e3)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11c63126e)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xeadce252)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x15069928c)) (leaf 0x1ee3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(prev h 12 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 38 7 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 45 6 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xea1cc32835) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x12d82a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xbcd722e2)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13b846)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xea1942a845)) (.fork (leaf 0x15e27c4788b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10de14426)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12589a)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x14167b284)) (leaf 0x1d638c658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x12620c09803)) (.fork (leaf 0x1021fc3b86f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x102dfe3fa)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xcbd9031e)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13f8ce)) (leaf 0x2023846e8d1)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be35c678c7)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xe214426811) (leaf 0x118e2a26c)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe75c738c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x14ce9228a)) (leaf 0x1de33c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 23 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 44 6 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x4e01c)) (.fork (leaf 0x1ee1dc33837) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xfcdf23e2)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xc4581300)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12f65727a)) (leaf 0x1151dd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de33c5788f)) (.fork (leaf 0x13625c49883) (leaf 0x2bb))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x113e2026a)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe0dba24c)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x146685286)) (leaf 0x1161ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0xde19c17827)) (.fork (leaf 0x13224444809) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10960b264)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x123816)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13ae6e4da)) (leaf 0x1de39c63867)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0x11a804)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x139842)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xee5d53a8)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x148860)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 36 3 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 28 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 42 7 (by decide))⟩,(bitC h 53 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 25 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 39 5 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 17 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xfa1d439865) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xf45e1258)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb9d6c236)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x125e44274)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xf61cc1d833)) (.fork (leaf 0x19a2b44888d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x10ce12422)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd8daa248)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13f6774ec)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x640a813024043084)) (.fork (leaf 0x1021f43d86d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xca13422843) (leaf 0x101dfc260)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc9d8c240)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd219422825) (leaf 0x1346614c0)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x17a2ec5a8b3)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xe214426849) (leaf 0x11762744c)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xe5dc4250)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x14585a)) (leaf 0x1fe3bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 7 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 37 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 29 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x5)) (.fork (leaf 0xfe1dc39867) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xfbdf025c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc2d7e23c)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xd619431823) (leaf 0x12d653278)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023f44087d)) (.fork (leaf 0x1a228448889) (leaf 0x2b3))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x111e1c268)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xdf5b736c)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x145683286)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x18622c41803) (leaf 0x151872))) (.fork (.fork (leaf 0xa212422809) (leaf 0x107607262)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd1d9c244)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x139e6c280)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb1d5c2b6)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11e635270)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xecdd2254)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x152e9e28e)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 5 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 27 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 24 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 17 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(inc h 46 4 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xf21d432835) (leaf 0x14b866))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf85e925a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x11d88a)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12964b276)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e27c4780f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1348b8)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xdc5b124a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x14267d284)) (leaf 0x3e8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1322240c809)) (.fork (leaf 0x2022043f879) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x103e003fe)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xcdd94242)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13766727e)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c668cb)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xe615429813) (leaf 0x11a62d26e)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1298a2)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14685c)) (leaf 0x2023c4768d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 12 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 41 6 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 23 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 30 3 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x6704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xfedf63ea)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xc658523e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13165b27a)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x17a2d4568a5)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x114e2226a)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe2dbe24e)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x148689288)) (leaf 0x1e23bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x19226444809) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10a60d264)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xd55a3246)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13be704de)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb5d64234)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12263d272)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf05d9256)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1576a7290)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 28 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 25 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 10 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 18 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23dc738d7)) (.fork (leaf 0xf21d439865) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12c8a8)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb8d6a236)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x125643274)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x154878))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x10c611266)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xd7da8248)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x13ee76282)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x610a212422843084)) (.fork (leaf 0xf61cc3583b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xca12422843) (leaf 0x130830)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x120810)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x133e604be)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3ac578ab)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x116e2626c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x128820)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x149e8c288)) (leaf 0x1fe3bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 2 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 33 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 26 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 11 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 37 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 29 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xf21dc39867) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xfb5ef25c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x11e80c)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12c651278)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023c440871)) (.fork (leaf 0x16224446889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11161b268)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xdedb624c)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x144e82286)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x7a0d40e815)) (.fork (leaf 0x12622c41803) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x106605262)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd0d9a244)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x140850)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb0d5a2b2)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1388c0)) (leaf 0x1ea3746a8c5))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x12a824)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x14785e)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 21 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 35 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xea1cc2a835) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf75e725a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xbdd742e6)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x10aa13) (leaf 0x128649276)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xa213c2684b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x185703604))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10e615428)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xdbdb024a)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x141e7c284)) (leaf 0x1d632c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x18620c21803)) (.fork (leaf 0x1021fc3b83f) (leaf 0x14f86e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1035ff3fc)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x121892)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x136e6627e)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee39c6b8c7)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13783e)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xe7dc838e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x14d69328a)) (leaf 0x2023c4778d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 26 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 12 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 23 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 44 7 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x5602c)) (.fork (leaf 0x1021e434839) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xfe5f525e)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x11f80e)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13065927a)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x2bf))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11462126a)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12789e)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x144858)) (leaf 0x1e23bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x620bc1682b)) (.fork (leaf 0x19224444809) (leaf 0x152874))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x109e0c264)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd45a1246)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13b66f4dc)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb4d62234)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12163b272)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12b826)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x1566a5290)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 28 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 25 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 39 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 32 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xfa1d439835) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xf55e3258)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xbbd702de)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x126e46274)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x20230440841)) (.fork (leaf 0x19e27c4888f) (leaf 0x15587a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10d613424)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd9dac248)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x1428d4)) (leaf 0x1de3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1021fc3d877) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1025fd3f8)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xcad8e240)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x134e624c2)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xc214426811) (leaf 0x11862926c)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xe65c5388)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x14c69128a)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 26 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 11 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 37 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 44 5 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x7)) (.fork (leaf 0xee1cc33837) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x10a13f) (leaf 0xfc5f13e0)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc357f2fc)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13d84a)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3345688d)) (.fork (leaf 0x340580a012223846010) (leaf 0x2b7))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1358ba)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe05b924c)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x145e84286)) (leaf 0x1da3ac5686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x15a29416825)) (.fork (leaf 0x18624c41803) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1328b4)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xd259d338)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13a66d4d8)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0xb2d5e2ba)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11f637270)) (leaf 0x1ea3544a855))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xeddd4254)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x153ea028e)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 31 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 17 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 46 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee39c6b877)) (.fork (leaf 0xfa1d432835) (leaf 0x160eba296))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xf95eb25a)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xbfd782ee)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12a64d276)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x20238440861)) (.fork (leaf 0x14224447889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x110619268)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xdcdb2362)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x142e7e284)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19222424809)) (.fork (leaf 0x2022043f841) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1318b2)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0xced96242)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x137e6827e)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c678cb)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xb215429815) (leaf 0x11b62f26e)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xe9dcc252)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x14f69728c)) (leaf 0x1ea3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 20 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 34 7 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 12 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 41 7 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 45 4 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x6d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xff5f73ec)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0xc758723e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x132e5e27c)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de39c578a7)) (leaf 0x1aa25449815)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11562326a)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe35bf24e)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x148e8a288)) (leaf 0x1de3ac738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1622b41882d)) (.fork (leaf 0x11e23445883) (leaf 0x153876))) (.fork (.fork (leaf 0xd613425843) (leaf 0x10ae0e264)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd5da4346)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x13d673282)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb6d66234)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12363f272)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf15db256)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x149862)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 37 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 74 [73, 106, 10] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 28 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 10 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 40 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 32 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 18 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12c828)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb8569236)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x124e42274)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15626c45883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1338b6)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x124898)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x13e675282)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2102202402803004)) (.fork (leaf 0xfe1ec3583b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1005f93f0)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc8589310)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x133e6027c)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3ac568ab)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1368bc)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe45c124e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x14968b514)) (leaf 0x1fe3bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 2 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 33 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 37 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ea1d432835) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xfadee25c)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xc157b2f4)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xce19431823) (leaf 0x12be50278)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xee1cc33863)) (.fork (leaf 0x14224446889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x110e1a432)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x12689c)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x144681286)) (leaf 0x3e8770ec1d6388650aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xde13c1780f)) (.fork (leaf 0x20220438841) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x105e04406)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x122894)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1386694d0)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3cc738e3)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x138840)) (leaf 0x1ea3646a855))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xeb5cf252)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x150e9a28c)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 21 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 35 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 42 3 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 24 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 38 7 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 45 7 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ea1d439865) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12d8aa)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xbd5732e4)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13b8c6)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xde19c27847)) (.fork (leaf 0x19e27c4788b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10e615266)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdb5af24a)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x14167b4f4)) (leaf 0x1d638c6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14620c11803)) (.fork (leaf 0x1021fc3b85f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1035ff260)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x121812)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13666527e)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de39c678c7)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x118e2a452)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe7dc8250)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x14ce92522)) (leaf 0x2023c4778ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 26 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 38 3 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 29 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 44 6 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x4f01e)) (.fork (leaf 0x106a0b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x12f82e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xc4d82302)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12fe5827a)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be35c4f897)) (.fork (leaf 0x16625c49883) (leaf 0x2bd))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x113e2043e)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12781e)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x146685508)) (leaf 0x1e23bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xee19c1b827)) (.fork (leaf 0x15224444809) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd216424809) (leaf 0x10960b414)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x123896)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13b66f280)) (leaf 0x1ee39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0xb4561234)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1398c2)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xeedd63aa)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x1488e0)) (leaf 0x1fa3d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(filled h 14 (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 28 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 25 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 39 6 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 17 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xfa1d439855) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xf4de2258)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xba56d236)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x126645274)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e27c4888f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x10d613266)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd95ab248)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x142854)) (leaf 0x1da3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14e86c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1025fd260)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xca58d240)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x134e6227c)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x117e2826c)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xe65c5250)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14be9028a)) (leaf 0x1de39c678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 11 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 37 7 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 29 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 44 4 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x85)) (.fork (leaf 0xfe1dc39837) (leaf 0x14c868))) (.fork (.fork (leaf 0x10613f) (leaf 0xfbdf03de)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc357f23c)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xe619431843) (leaf 0x12de54278)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1a22c448889) (leaf 0x2b5))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x111e1c436)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdfdb824c)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x145683504)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xda19416825)) (.fork (leaf 0x14624c41803) (leaf 0x1518f2))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10760740c)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xd1d9c336)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13a66d280)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb255d2b8)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11ee36270)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xed5d3254)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x15369f28e)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 5 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 27 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 24 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 17 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 46 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xfa1d432855) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf8dea25a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xbf57723a)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x129e4c276)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xea1cc2a853)) (.fork (leaf 0x12223c46889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10fe18268)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xdc5b1360)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x14267d4f8)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15222414809)) (.fork (leaf 0x2022043f861) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x131832)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xce595242)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1376674cc)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da3ac668cb)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x11ae2e26e)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xe95cb252)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x1468dc)) (leaf 0x1ea3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 27 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 12 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 41 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 38 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 30 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x6a054)) (.fork (leaf 0xfa1ec3986b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xff5f725e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xc6d8623e)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13e8cc)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x17e2dc578a7)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x114e22442)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xe2dbe37a)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x148689510)) (leaf 0x1fe3bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1922a444809) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x10a60d418)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd5da4246)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1418d2)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb6565234)) (leaf 0x17e27c4d897)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x122e3e272)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf0dda256)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x157ea8290)) (leaf 0x1ea3cc5a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 28 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 25 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 10 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [77, 75, 95] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 32 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 18 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xf21d439835) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xf3de0258)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb956b236)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x125643484)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xee1cc1b833)) (.fork (leaf 0x19a2b44688b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x10ce12266)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xd85a9248)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x13f677282)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2402803004003004)) (.fork (leaf 0x102a03) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1308b0)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x120890)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x13466127c)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1722dc5a8b3)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xc214426849) (leaf 0x11762726c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1288a0)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x149e8c516)) (leaf 0x1de3ac678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 2 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 33 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 26 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 37 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 29 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2023c470881)) (.fork (leaf 0xf21dc39837) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xfb5ef3dc)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x11e88c)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xd619431843) (leaf 0x12ce52278)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023e440879)) (.fork (leaf 0x16228448889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x11161b434)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xdf5b724c)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x144e82502)) (leaf 0x1fa3b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xba1540e815)) (.fork (leaf 0x14622c41803) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd212423809) (leaf 0x106e06262)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xd159b244)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1408d0)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb155b2b4)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11de34270)) (leaf 0x1ea3746a895))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x12a8a4)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x1478de)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 27 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 24 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xf21d432855) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xf7de825a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x11d80a)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x128e4a276)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xda1ac2684b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15687c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x134838)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xdbdb035e)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x141e7c4f6)) (leaf 0x3e8770eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x12222408809)) (.fork (leaf 0x1021fc3783f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x103e00260)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xcd593242)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x136e664ca)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1a233c668cb)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xe615429843) (leaf 0x1378be)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x129822)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x14d693524)) (leaf 0x2023c4778b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(prev h 12 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 41 5 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 23 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 44 7 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x5b036)) (.fork (leaf 0x1021e42c839) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xa611421803) (leaf 0xfedf625e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x11f88e)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x130e5a27a)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be36c4f89b)) (.fork (leaf 0x16a2644a893) (leaf 0x63e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x114621440)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe25bd24e)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0x1448d8)) (leaf 0x1e23bc758af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15226444809) (leaf 0x1528f4))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x109e0c416)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xd4da2246)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x13be70280)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb5563234)) (leaf 0x17e2844f89b)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x121e3c272)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12b8a6)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x156ea6290)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(finish h)⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 28 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 25 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 39 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [80, 77, 95] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 32 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xea1cc32855) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xf5de4258)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xbc5712e0)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x126e4648a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xda19426845)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10de14266)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12581a)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x140e7a284)) (leaf 0x1de3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x11620c05803)) (.fork (leaf 0x1021fc3d85f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x102dfe260)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xcb58f240)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13f84e)) (leaf 0x2023846f8dd)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba354668c5)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x118629450)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe6dc638a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x14c691520)) (leaf 0x1fe3bc678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 33 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 26 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 29 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 44 5 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x87)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xfcdf225c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc3d802fe)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13d8ca)) (leaf 0x3b83f0700dd1a83304e05c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x13625449883) (leaf 0x2b9))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11361f26a)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe05b9370)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x145e84506)) (leaf 0x3d83f0780ed1c83305606c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0xea1941a825)) (.fork (leaf 0x18628c41803) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb214424809) (leaf 0x108e0a264)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd2d9e33a)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13ae6e280)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xb355f2bc)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11fe38270)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xee5d5254)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1546a128e)) (leaf 0x1f23d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 28 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 42 6 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 25 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 39 5 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 31 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 17 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee35c5b877)) (.fork (leaf 0xea1942a835) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x12e82c)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc05792f0)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13c848)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xd219c32863)) (.fork (leaf 0x16224447889) (leaf 0x15787e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x110619430)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xdd5b324a)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x142e7e4fa)) (leaf 0x3e8770ec1d63885506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xba1340e80d)) (.fork (leaf 0x2022043e879) (leaf 0x150870))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x105603262)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0xcf597242)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x137e684ce)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de3ac678cb)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x11be3026e)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xea5cd252)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x14fe9828c)) (leaf 0x1ee3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 12 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 41 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 24 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 38 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(inc h 45 5 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x73066)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xffdf825e)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0xc758730c)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xda19431825) (leaf 0x13365f27c)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1622bc568ab)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x115623444)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xe3dc024e)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x148e8a512)) (leaf 0x1de3ac738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1622bc1882f)) (.fork (leaf 0x13623445883) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x10ae0e41a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd65a5348)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x13de74282)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11b806)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13a844)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf1ddc256)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1498e2)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 28 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 40 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x177422f440b872a102c23145978b2a22fc2cb467b8cf620fa1d4c3a908c519d6420816708220ffa338c839056a224c15842b5856a20e2335c5db108110e623984388ccf0fec42044c184f609dc22e406d80da130441d4665869a0d5405e836908c115be13f856e88a71bf422987008cc720dc40885f88cc311a42e9851f0a31197e07483568cbb21042e985c18fee1f9a2ddc5bb0b8215c232dc20702da07e232cc52f0b29195e234851f0aaa146232ac16103f918f633986fc8c4707f444481f68c1b1c0c46a87008c0f203437e45f7906201a410380a48b131d743af845e8b0b203442045778e661cf4426442f885e207c41b45718e1615c22bac72b0e4e21322b8c70f08c515be13e845c8aa7167c45e85988a8f20043fb83fe8a8b20dc0db88730365150e16c82d708b9150615c82bf08c114fe6538cb6890b121457e453d890a2bea29dc48515f114e62428af68a6f121457a4317862e283a29ac3171419145e18b8a0a8a2b0c5c5044513862e281a23dc47b140113ee23d89fe89ef11ec4fe44e188f627ea26fc47b13f111f623e89e289bb11f44f044db88fa277a26cc47d13b9135e23e89da89ab126c4c544b389362622258c49b130d12be24d8984895b0b4c4b4448d891a2562255c48d12ad124e249894a893f124c4a4447f9276127c23f892c8953127c49440ef905a03ba253c72d107912962cf88b10b39128e2768624894320c402080a0893b14a42ce449588ce12ec25a4487962219ec589448595e2000457944818ec21d8c22f4049851e012414b447d93ae11a44ec447b93ea27dc075c5350a6e20dc075883e88f3279443689e688ef284450981138226154c41a4317940611b4502400b801626cc4e1400b89420c5c24d898d090625fc24a896f091a257c23d847908fa12042428477001632d465988ee8017002c47e447788ee242a242c48512291206240892288fb11f4499447988f2250a23dc48712a10c5e24d848305a61234249899f134226444c5897b12fa25cc4b589591296127423f847b125624b4493891b062e246224ec93b093a24da250c9a31361127e24f891708ca246224fc47b1235127627c883289372604235898289070b4c24a896c85a7126c24e848308fe11ec49e893f126e24ac496892712360b4c48c449d8926253224dc48d12b5125624a8493090e253a24ac48d12b9124e4a28003128d12364a9846712a9121e23c8483128111e623e8479126111f6240847d124112062428481122512162428487196632c44764487801623ea242c4771211120e23c847f125d11e623e8479123d11f6240847d122112062408483196232bc4754483801623e2240c477120d11fe23c847b123911e623e8479121d11f623e847f195e32b4474447f801623da23ec477120911ee23c890d08f611f46558ca911c911f600588f288f711dc480447988f211ec6568cab11cd11ee00588f488f3240c23bc82d11fd002e41488f080130024455800a88eb0024454800a88e70024453800a88e30024452800a88df002444e800a800f0024446800a800b001442e800688db001442d800688d7001442c80068007001442b80068003000442a800288d30004429800288cf0004428800288cb0004427800288c720bc415884888c320b4414884688bf20ac417884488bb20a4416884288b7002c413800888b31f5c00544578d1a001a22ac683000d114e340800688a3195c005444f8caa002a226c547000d11262a28006886f150c00344358a82001a205c53f000d101e29e800687af14ec00343d58a72001a1e6c51700050f1e28980028773138400343a989be001a1cac4dd000d0e4e26c80068723135c003438f8966000a1c1c4a7000d0e06252800686ff128c0034341893e001a194c49d000d0c9e24d80068633120c001431788fe000a169c47d00050b3e003847b00090a96003847900090a8e003847700090a0e003847500090a060038473000909ce0038471000909c6001846f000109be001846d000109b6001846b000109ae0018469000109a600184670001099e00184650001099600484630015098e004845d00150986004845b001508fe22b8008847b1154004423b88a6002211cc451001108de227800884671134004423188920022117c4370011079e21a800883730f5c00441a787aa00220cdc3190011061e18b8008830b09cc002417b84e200120acc26f000905561368004827709ac002412584d20012091c267000904561328004821b098c002410984c20012080c23f000103fe11e800081fb08ec00040fb8472000207cc237000103de119800881eb08c400440c3845e0022060c101000902fe07f8004817b03f400240ab81f6001204cc0f90009023607b8004810b03d40024083817e0002040c0bd000101fe042800480fb020c002407b8102001203cc07f000901de03e800480eb01ec002407380f2001202cc0770009015603a800480a701cc002405180b20002027c055000901360298004809701440024049809e0012016c04d000900ae025800480530124002402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x160c41a42eb85d620ea3bec77f107d1de63bc883e8eeb1dd441f44758efa20fa225c47508950296052883089c711ac27146f18de220ea077c0eb01dd03b6075882d01d901be269882d00dd224600082408de71bcc41d446f88d20312174c2e910750bb6176883a85df0bbc41d42f385e620ea18dc46f063515262368548911b119c02d409f813e20c2054c0a91061028605088308147028c41840a7814e20c2017c465005d09d6002827486b30d6441f436186c220fa1afc35f107d0d761ae883e87b311c41ec412f825e20d2095c12b1069015e0018056824f049c41a412d825a20d228cc4690a3106c60d88836836706cc41b41af835e20da11ac007046906d60da8836855f0abc41c457f8afe20d22bcc579106916062c088348af715ec41a482388ea208a15bc2b710710ab61568838904b002441248838fca21023f5c7eb108121c63f488408fcf1f9c42043f987f22102282c5051065140623384b489ff13fc41944db8a0220ca258c8350aa21eac2bf449389b612c44e789a3106626cc4dc89a7092621b64c7899109df13bc41e44b1936612c2432cbb50e162eda094c12910692176420880f0bb61dda42dc25d04b6181c41f48598b8615c242bc83d11b21c8242aca450b56291a429c39f07661efc347449d8b46127216ac55305aa169c2314851809a1182427c7bf0f3e236a3e6c7cd127112c625889bc8827104c63d4849882631e23d8c7b112c91e763ce8974908f1ecc3cf4845807a013c1484749837e06f4230824f0e920a5a3e0cc5518ae1f041e9883e9087063c4378192877b0f3c1de884a8f8331543e08c56905f034c060819085832d941608b6690572a5c3078a9890532ed43888bb6904f1cfc4194821851e049414848098b6e056c231800508c1200656b822315a91ff65528aa7152e2a64545888b15051b465b286d116cd17e62fc88368ff71cb43948279051d1fe6409880d107e096c1b047f581d20d7a3f8c2970fb3217c14947d7906e06d40d6835f00b21cd23eac7f50fe221323e9c83d0aea1c823e7c253083e0d3232cc70d0e122132328c24f06d20d422b4c8310152217c0524563906e134433145598aaa156422f4223844620dc328883289eb082c0fa44b3830205fc22e44ad89a213fa24dc5330b29120e3df865888fb035c392447b85fe1c4441d4479892e1264159c2b310710d6e2b3856908bd0c5e192839f06990b4e1ad883e858b158c2ae845e811f2d941628b66801711e43e7831708f612344f9847d096612b400582d30906126c4e989d5134613d44c789c512c2023c41844f592d225f43e98991138e25cc27a88328fa7262c4bc8989133a26b44d989be895b12b44cc89a3135512ce4d184b3135a270400589d48f9f11dc50e4479946228bc3e78a1f08f228823e7c48d13de13ec29a84dd88ee286a246c4dd0f9e12c44e0848d096626ba3e7c9d1096226cc4de44b1891a268c4d5449388fe2652246c47f095a266a23fc4b10f9e1f4c24684930f9a11fa3e9c7b112cd1f3e3ce89768f9b20cc49b849912691f2e571800715c91f0e58f800516411ef641e8b2d0d591d0641e8be70e822f92309cc4b07663132209c61318ee104c63a46138c2621023dacc9708ea326226acc9f00123282259c4ad133a13543ce848312f512b625987b50f6212b23dac79d12f11ec64b0883100d6258a243c7b116262c44243825f107d1ec641c8b110cf22c4a3d7c1bf031e1eb60318830835b06b441b47a7907a117c34f47a3863a19923d0c8410cfa1f923cec97109a625ca3cdcb5f16e62dd45b28b6716b222645a742099582082456147998a52166a37ac79f11bd0dce615837318590f5637a883a85ab16541ea859885970b5416584608f2f20dc07087308ef7056c09347778fca21020dbc1b7106d0ff61fe88408ee320cc276864509fd1dbe420880d0eaa1f922bec57d10691d260dd81bd038211841638749109505960b1816508b91d7614b804906aa0d340bd80bd08c11d4e08684608ea30e6c1d1884a8e9f19dc382474d807e20d23a4c39b05920a5a353c16500b51a8635086a708bd1cd61b4836b08c10cee044808b08b90ce619d833908b9140e41c82b70e9620ca1c8c8330a060e4427f47338a820a42377c6ef10751c86390883c8e6306f40da472f837e118238dc06901411c6638c871b08c51c960c6886503211c8e1b580d106a51c7e08386228dbf0d84438835a8d0b2e2c36f8b8c8c2731d463b86850ff220ea308c6130c22213238ec59d115e166a385c7170e2a118a37bc4cd09011b9620f82ea8db31d643ab845e85630ac441c46d594962982367ca9703862a62366c6730d971c1445986fe8d931bdc41d46c7864a19d2362c705116a1c0a361cc5f08e23182360c88503e91ae66158c2d0f0e1e2423146b78e7e1832269c4d310651ad65c38b9c8d672fc42378bf28d37320434d46b191360ffa301c603106d1a7619283f888e711cc645469b88e63222178c2f110751a5e2a5852f0cc11a5618f868c8d231dec41f45078a0a22bc283464990121924412468f8aae1e7a340c681106d1a36420842d0ce90bc6177889105e118de2a686370d1716942ce46898b4a16a4426468798560db4616468598ea108463b4473990a11cc64346838bc6178422f4681901e14cc2fc467f906e198c40884530bfe0f5c231467d8bbe) (ReplayFast.packedGroup 6 0x12243d585a7096312c445cc8b90af925763df849a92b711ec23049598f8a20924abc3651095182e3058462877f0efc41f454f8a96153c22f495594ea2a2a1d4c83309a21c0422983a90a090efe1b283bf06bd2546419874712a1254e2b884630cd21c124a8c83309a2125c27f487783e621dc0fc494f85aa20d24a6c8370a4e1824300494b889a101c3004949908205b44a3c41507f12516266850092870eec1cb49418aa2159427a8834927f080c10d8622927b080c10c81f8927720dc29984d1103617e249cc3a5007e0a3a49bc62b0a9a1892097c835025621ac0974935817602e4425455b8abe156c22f47b98f7216a42cc4765843e07fa3adc3230642117219bc76510820cdc3ad883e92670324082846e8e370a444478294898718ac2ab8624896b130c25a4421882a10843f342279062084c38d421d843a089c425489f81aa0ec412987cf113e0d2a498c247112124be41d841500c20baa496c24908ba032c196817d1257038c2374929866a0ccc22e4875906a0ec406a812710ea04a2493c14502921182492c06905d5248e129892187620a3a48fc32d123b103c20146df8dbe20fa353c05d0d4d246e27285008e5b20f4355430f8e5a0c3c41d48db906202a443380a28f6330bc3d848d99816308246bcc0b183914ee6008bdd0a75234e5dc8bca919b121c5d548c597222eaa45fcb91174922de5b58b7e91672cfc5aa47cb967e2d6a3dec7cb0f7922c654e8ab091572a7455b48a989522a1a404ca71150d1ed65388a8c88ef11dc5304433886628f2361ca251479184e2198a368a6f289451b44f7895e236c5dd44af890e23645d34487890e235c5c94487890e234c5c04487890e23345b64487890e23145ab4487890e12bc27b8537160d121e2438b40895f184c25788bf1591184e28988b71565144e26f88b3153d137e25488b1151112a625488ab14e512a623b88a914c511de22385131499111e21984df147110ce26b8477144d016e233808900be05dc02d43158b62054c4044071862a01c2079c43301e5057e223815e88ff11fc4dc84a90f6a273226bc47f09ae1b0c4dd44138c26104a46fc8df0825239630988e49233237c4724917985230ea48acc271875244e6148c389223309c61c490f980e305a486cc071829242e5ea874092132ecc5e3490797622f1a482cbb31789240e5d88bc492032e1c5cf48ff97122e7a47ecb6116ed23ee5b18b7691f32d8c5bc48f78a722d2a3e1c7c31695121655e848491eb2afc24248c3957e230a479ca95155123c65498aa891df2a5455548ed94d229f2475ca6b14fd002e0058a5891d3002c52b447f91d211fc4cb48e9932626a226acc8f09a914d664684d489f7323c64944dd991a324a246c48d148112ae2468a3e801712340058a42892712ac514448d91d2137429a84fb092612344f848e9895628b2473c4ab1455135664884d488e7320c239441398e6104a472cc7108252126637884891c331b442446139892184a46fcc470c251f3662287cc91bb310c3e647b198821ec23cecc3f0f611d065f1879c8a7b2f8429e46b397be1acc3a08bea8d671acc5fb48db974623665c788d796fa234e5b488cd96a623162438b3c8a732c3429c47c3961e14e228bcb0b0a2d145658485148f7b2c1427b44878a6e1ef43e18b03090e2c523e1c7c316451ef63de8b30890b2b4424248c395a61212270cacf09c1200656684e089b32b2c26c47cb958e12ba29bc8bf0a6e1f2c562880115b11f2e3e58ae6917f2abc45bca9b11672a14458ca6f1157297c454ca490a2728d426fc4771445135e4e584a888ef1ed423b851309be27a44e484d688ef11dc50a47b5936e1b0e4c989a4893f249c24f453f924a127a26ac53f09aa1ed464e44d589aa329229fc53f0d861ed464d46c389aa328a309c6c318ba184c62946c38d86319a3e6c7cd18b6184c62847cd8d8631923d8c7b118b2184c62747b18d86318a3cec79d0e822fba3cec6b317f514f629e874117d914f63598bf88a7714ec3a08be88a771acc5fa45398a7214ec2438b1c8a771f0c59545398f7a2ce228bc5170a72121c58d45398f862ca228bc7bd166d145628a8517090e2c6228bc7c3164d14563de8b3489ef13dc28a8487162d14563e18b2489ef1ef45994485890a13dc4008ae089ef1f2c57744e18a7a13844008ade89c31f2c57644d98a7613644008adc89b31f2c57544af8a7212bc4008ada895f1f2c57444ab8956145c24989ed09ed12ae23b8a18895312a428a84e109b227aa254c477142d127e257879d0f6212ac24f84a90f991d4e02088308e972f6c5ec874b17b20c3c5ed474b894e20ea120c74b10650126000829700921d4c12047e98822108c3f444b9840a03540c844b588ce12e425a44bd88ce12f425a47998b461e62453c46700ba016a452c6f50f3e0f4c41c40c588d20c8c06580c48ef720d401e877a8d4f119c3534731906e0374398489d800209241908240913711a408b80e50189204e406883f1022204c32f88368c9300243244229844608a244bc2070ca920b62d88153138e27142858809016220c2200c1f510f207e2081c46d06d6037c0a280d102050fee420840111120fea34bc75f0d2d021e235808687ff0ffc42043f787ee21023bfc40110810d5e1ab883e8c03180441b45fd8bfa20da2ffc5ff106d17ee2fd88368b07))) (q (ReplayFast.packedGroup 6 0x133c2804a8785ae2a161238277137129f601a828e94e720f42768a708ffb2a9c3fe8a81151507ce0fd886903e529c641e873f10ad141e283883294df117419d802e94d7267c4bf84628cf707c45564619952e186454c425f84be19ea515c589145510e6388843894c70e7c3994749873e1d2251cc36d06f220fc230878714712986184884a908b2084422846094bf28346084a5981ce264a1e2c83f078a0d7a279c4f309e2117a52bc83b04a2219a526c73b0df9292e2ed8a4990221fb23ecc39f04f215043ec875c917b150441c486790760bcc43382ec8bf3190c2fc477d8e7e20ca3bcc83f0efa22f43bc406b80d620c251fc835074a28fa3a4c71b00761d22521c5d10fee1fb2520c03b052528fe01f81288e6709e43994a3d819a062a51cc00308c528de05e82d28f4f094c3ae46a5907a1a943d340c9819228d6109818a946300ec1868a1c945f20f439686a90d051d3e39d874e945b00ec2304a27902220345134a2b901a1fb2514c4ed1065289e41f8a0b106d13be2778832944b139c4a24943908225dc438463f901e220a2d2c0a100ea028a1ccc63f0b49056e1cc894282a72914523815302b61182511c8e7091a295452989c90d852876129839f051d026609480990255286e0c580ab031d28661268296942f061423049378c8a24da34ec841081e1a723e7c39f0f9d28561b4824f0695284e03d80750311275641a80d50cf300dc087812884bf19e412f8838921726cc23f48df882a0baa29fc53f11bd1d2e3a5890a8a7727543a5853a8f6314fc3d8479d8a7e1e72359c74b0d65239e3e088e68f7b25943de451592ca1452289c7c1093e144c55b451792ca145a47bc96511ed12ae3e084aa89271f042494433893e1f04219448d8f821232243c49f12ca1f042438ba491531f0424f88a889bf1f0424f84de895f127c4b287c1095d184e24f87c10c25284624f87c10a262ac223bc7c1093e11da223c7c1093e111a26bc7c1093e135a23fc7c1093e11fa254c7c1093e12a454648ed801623b2475c00b11d523363e08965093e233248cc53f1231104e29f841291cb14fc47247cd8a7e1f3246ec53f11b9243e4ea890e921b2754486453d8e9614f23a0c74b17ae1d02507c9d5180528364ea8c049417039c2374a0988c21cd4128834e940f04a4016812c940b045c08c845c940720fc500c0e9036927fe08f812108b9186e3678aa48c33186c30c846293fb1a8c41c49fb93c20c6c42549f98c8a158431248cf8de2233c3794875906a00fc109887493ef00d405049f5806a1c6a4f9ca9703a62a624f8c25f0e09274e15f803b05291f0e4b2874b13aa14fc41b8a830d9e202455088ab1576138446185170f862d1c47e8b5d0d6a2dcc4818b8512162e644868bad12222f0448c8bd108e614f44e98c050d3630444708c23186a2372452c8a50f3e1efc41f49ef907601a420f82e893db21042ed881111051006103840093d720dc40785330c0127a6322859e93cf046c4f2c21f03f5278e24f87c1088e215436a49e185760af442549df8a82096415b46ef80d201ac377419380c606fc0c949dd81aa2772113c831007e0c341134983883e260a4eec03f076204c24edc21f03f9276641c82c116e5245e29f8c25134a245c47288dd13a311cc470869b13a523a6208816d0e49231e2fd88c70bf1002e3e088e913b228cc4eb89d100152766255800a93af053450f49d597fa0cdc5ff47c193ca035c4f3453f8f8220e43e38c56893f127c3a9853e93a7325426a49d1892612324e7c4e7099614024e6c11113970f0c1cb40339062022c10580330141272642a8a2093870f0c1ab4383821e0e0a018c043006200ba183c3070622212a22ac45508e9270627384eb08bd12c641a85a70aa212c24dfc45f0db214c432b44db9022207c3bf4381906a117c2ac851f07010e0e019802e86830d041c184da8653141419484fe937b2104408887093770f141cb452988be0b1429185289373096c44849b7830a0c14230445588aa1dd24d8c0bf08c112962d18527094926be406896885870b0c23049ad885a100a1bfc21f06fd26ae2d184628b4b16942cc49a989a606b24d3c81109a21bf24d2cc35186e1a1c60c8c1e930701a44c149a1983e30c24cfca970c2a2a624cec855149d266e1d7841b089526665ca8ba9177911fe4d1847e932f2dbc4cacb4316b116fe52285bf148d00ae052802b01410536522814d148d0ee61dc883692d315c4365860d0cda131c2314529890225a2224c52908ea11242ce4993907e0b4c449835e931b20d429085bf0b01262e38784c70e0126266068c1e930f185c23148b9917215fa4b7c49b0a6625ba2dbca450b6e291a4c2ca6d14e9260e06a818a93031044201497f952e185c54c4719976a1c645db497d81aa0d4a1ebc5ff07ae17e24bdc0ad046905de0ba817708b925e60b4816b08b916c652285b1148d25de4068431107d0ee62648701077217fa4abc36712ad25d610782031095146e28d851892e72044268856307ae17fa4b8c5330f7e126c4b7c3410b3925b624b883280db01b4050496b938e271405880b708c10f6628c845e82a305441ec496988be147428c4967975a2f024b2caff04aa2c021bfc11b03e5097612e8890864f0dfc19384da92c7258c2b8870092c722d42648952870315ec1c0858092c31e943d4884c92bf) (q (ReplayFast.packedGroup 6 0x1fd64088837101a25dc50147e1842627723a9c973106d1d462b089408d87173c25d891a8cbb20fc21687f48c6b09c447f44c586662a1a25bc37b14710f7e467883a8707022c1c143b78b9212dc262850086170c2c4cd43ad91ce1b0a1d5c2230c86188a173c5c91219011e023883d0e7e20ca172c8c7106d0b8e35586a908bd099640687ea846b0ebc1d3884a841b1fdc43841b98372212a101c811101a151441f41d7908211141fc41b781aa20d2023c0471079057e5e8853c82bb10c43f5415790821d8c32e40f1892e1652077c3370eaa0fe2052c4cd0c19011e56d883705ca0b8c173830505f20c0403c807f00e601f416f86ab0d5220cc568817901de10b42a281b10442086456f80e7014a011c0eb84cd097628941fe87e10e010296052843d133503be03f807906020be41828adb0d561aa434c8ad1106e20cc17282e305ce20fc30684cd08be2b8407782210432011c078843d08960edc3a8855c81e3212c461839b075a1572077c07300fe01e418082f905ce0b8c1728adb060a1aac3548ad1106e20cc41f860d099a2b840bc81b30856083441f830500fa01cc03f807915b61ab435586a90d4620e4568883702f206cc2178705036e03ac17382e5106618342668ae108be11a436c82df02ae20d432b85cd01de080c41840ef906a099411a83df026616ac00f801901de05740af80f0841b011c35586a908be083421e899a841b1a6442588c307360eb42ae40a58d321a8c41c86ad13c20a5441880a501120cec01a89b8808f1aac354845f0d321a8c41c86ad008e20d431a85590a3e1d4c1078830808f08341d5402f808e00ba1efc1fd03f62b741ef825c82af080411a8157028e0b143df871c876b0ed422543ab8d32212c1d588c295c32b7c41b4753909627844618295075a1d4a568c83705ce2104570884110662b8c0b785d515a12b8e2738a250dd61c82570c45f090219740b08a2310612b7e0b08ad095b70b8c173830500f201cc03e82df107a1aac3548ae115b62b7c268883295c321044088ad30cfa133c56c4adf95a61834380883f103e0fec19a833315ba22344948831006a029a56ec33b10612b6e0b7816d1082204456984cf107a2b6642086ab0902220a4dcc92913712b5e42087f715ab172c4de4ad390221c02568ca2310612b3e3aa884090471154231459b8b4e166a3ffc7ff10452b36336897108c5267640d899d107d2b262408a1c957f148c28d49ad82f226b2524c16d144528763fb8a1c9447081c0c74a1d8b9629224dfc8ff08bd26ae195832d08b9247e48e891f065611724cec81f10220fec18f8840921b12ec54448ff84da09a42e389be8ea71d4c2bd48d38e9624320efc1df106a03545644827888e11dc36a814d14651eb656688291075014e0298059031d19ee41880630ad1135e5de83ed941e2f3435943db8d3e20f203dc07900fe063a03ac07500f6063a144c5a71355077e0ef8721107a1cfc41942098c8618920efcac901aa287c24980cd13222b2c4f9820907da296c53688ed107a2dec1f08c7d17920fbc63583db061e1eb42228c3d0512077c413820710610a260c787af00fe01ec5408bb511e2268c04f80a512160a2433d802514461b0c4ce84d7090a150c5338a6511ee2e845c58a7914ea1cfc39d8a8f0ffa2a2c4da883916a22ae455089e3058223f44008ab510121ad428b84d91162240c5a385150f7a1d2c5ae8b430f9622cc4ec8b6f116e2e145c188bf17322e544698bad175214ec55f48c38d5a1a8c14b89e11071209e1f683db107a2b2455687ad01aa287c0c787af00fe2a0441384d690b3291452385bf10b113862ec85d708bd135e26b8b8b107a215c1f683e117920fbc63586a3088a30f45da8c7d16f62cec1048a6d14b626444858a2314ce29e454784930d8626745328a750ffa2ae44008517168e23b44f988f1090a23dc5458aa1156a136428a8b4316be23e435a89d9170a2e64482874b10720b045a88b5916de2e0c5ca8baf17822f4429e8a0d121e2e845d48bbd179a1acc5078c13122e302460644d7907a215c356830f15920b6416b84d7187a033450e845d006a20c226bc209134620f442b8b3b14da0fb452d89911596135c5118a6714f22a3c24986c3133a299453a87fd157227cc5458aa1156a138428b8b4711da23c446188f709b214545a18b5f11f22b345d08b7b07c231f45e483ef18d626cc4f1880911621ef43e58b75170a23fc481874b0d462b3a54ac4d309a22a52567cb3b10722d4416088b316de22dc5c18b9717362ebc5d48bc1177a2f445e6853d0d662834507890f1826245c6048c0c959b2ed41828bb69597008400f896b10612b261f683db1552081c4184ac7907a1a8a55fcbc1177a2f445e6853d157d1ae634386b9107d22665b2889916cd0a261878b3b0e520a241744ac591a614ea55fca0d0d66243c5078c13181e245a55ec72510612ade60f8c0918191d0e419874309fd17f62ff88bb0bf92ace41f836b01c2264a2aec55d0f7e1d643cf4ab188be1aa2087c4ef1322242a05ac10b021e1172057c957015e02d439a4aaf82b21182555c7351553062c03b8190954f20dc540882b153f2a2c5504a9d883e01a40ca479b8f36276201cc03915370524098472f837a1cba54ac087037e20da549c5a30a4e1672546c83706520f5c1d44663906e133c2ef86629513) (ReplayFast.packedGroup 6 0x283c264860c836306f40c841a3817a0d520cec52f0b3903f62488a0c81c3270c41f40cf8b4615fa042c1c10376212a02ac055107a1a8a02ac83d10661cfc1da8721061e000408082d710760fbc1fa83e700aa1d544068ae7036220c40708839033a20dc1ee80f901fa021452981a305a61d72042c833101a20dc52980850aca154416281f3106a1334111803f06520a5423c8968810b1efc4e98755106e02143df89d3101a262c111821f070a0ae42a0872f08da1c944b480cf0506122c4a743858f7e1d543f883b3073e1e7a042c1f3010a1fc41d983850f3d11e62368540810b20dc15c85410e5e06d40428724876b000416b883b107a0fbc1fa8055101a20cc39f883107ba13bc27689c109ce100432d82c504461efc241848b12d212740d1883485a7214c41a41b18a8e21dc3f640e1907a1a6202ac19d07ce0f741fa83ef05ae20ec07c80fb01fa0404000883315c220f439f8831106e20e441f80e1107220dc419883100aa1d4416284ef099a12545294055907a20cc4188063106e06fc103818f032a035c16984ef0fb2270427585690902174c28c805503610b4e419883d0e7e20dc0df883100c6081c0c783190e421cb418788771062018c41b81bf1066081c0ca80d7031e20fc486848108be146407582d306ae06d41e788a504320ecc14b844b0576255a070c4790ac21d442b2855109de21a40f988350e420864110803f061e0a541da854113c203841b882d288f31f7c5738ae1106220dc41c883f0cc22b9c5708831107e2b4c07081970a821fc41d988a506c211e43418877040e196c5728345031511e641f8a41107a1cfc4188ad301c215043f883b3114a11e41b0819701d62ba428c856b0fc620fc32b80eb05a60d5c060869915851f8e41a883f15a603842a083b10fe115ae10380d703162b9432d84ed13d227e4390856b061e20d401f82948cc3198443b8725146e15043f883b3114a0d141b0466195c220f439f8831107e20dc330830f06260c2439084ef09da270449e87e315d620fc1d988a506ae03ac5604aeb8fe2150407082d306ae0dc41de466195c220c441f8661107e20dc15e82bb0a8203841698357036a0dc41e788a5043225d44f083b3089519863f88295076600fc452883506ae0d840758ae90cc21f8a51bc83f01c228da3f1c83f08fa1c9428c80eb05a60d5c05e8ac28fbf2b9c41e873f0ec61f7c3f184811382133451287210dba1c02574c83d0e7e20c44e08721061e274c39a4ae7907a1aaa570c83d0d312b4e41f82d306ae0304561c8a50a820ecc3f84ac18cc22b8224ac5d5092906c607581b0914b0f0c45248778ba6175422f419d833a204441e82d7107621dc560883d11dd2b063f686ab0902133c28088330e7e2b0439045498a4218242d1854895831b745694abd8446190432d4877833a204441e8001106613ac273867d09021fb20cec19d07de000443b8833107a13bc3ee84ed09d6139c22f88310cb614b41118562943b0c4c530487785ae20ec419883d0e7e134439086db15a51e462988518863320f434c41a381f2040406a83b10699067641e83dd07ea0fbc16b883b0002068c2a888350f2213bc18c819d0902139c419419d943a035455e819d158221da3c8c7911065068e0d18830958313c41ad4a41958220fa3c8c811107a1cfc268879111de1c8456986db0fd90c5e41e86a28347000408080fd01f603e416b883d07ea0f741f38a4110762b9c561883d15d2294c41e85dd0ec614b428c80d708fa0d340d183b315c60d5c2ae83170d312ba622f86aa95cf20e43514ae5812e025414a4ae387a60df43cf4ae1876220d256fc83d0d452b0e41e8a1d09021aaa520c83b15861d5441e8831099e177c3ec84bd05ce1a8c34c8a4110712b0e41e84cf0bbe20443f687d90a021b9c390873f10652b061e8865e94832acc41f820714a6288c0c5854103460b4c1a28a410e691f662738832862f0c5c06987d894a706fc0318a4893732b0c10b8ac0891b26e4246887f147512362468a5290ff2914523887f146512de61584b71859142e285850d08c52b764408188928f134419446c7873e0924147465f907e10b432f44e99082150c4a344e58d8e2102043c4e509d2117a033c4610e5e019c029c07500f6014c04346c1896626ac237414d94420eb441a8a4f14a20534519853683ef1b040fb46f39076129c3794817902e209256dc2c50b291d960b0876495a3088c10f85fe95630fb4555c82917792a1e103833b03e916863df82890aa216822cbc7bf0b2d126624c883294ab20fc29987bf0ee928e6034818a941f15c4231866d0e092836325849a91e72a5c0e78a9891df1aa4355867c911723cc4778a9715322a3c541888b1501280e4d5840f07f52776103816d03fd276e08d89da921f139427484809187033444d486d906626cc436847e8faf1a64461474b8fae20fa3a0c74b121d14563a0890e89b3136428a44ab8956294a4dcc48d14a9243e506890e8d67283460945398d662ee45e745178a2e259429c8b4c903f145c5a447d18a2e2d1a359c6b3141d14f65e9853c87a70f4c3df883e8863207c218883687a70f4c3e88838842f085c418499b956220f24b9c0151371250e1a1834515552506420816f0c7d2496103897903f11126224883e921b12ec51248ff9076107c49248cf885a250a463c6a31079)))) (q (q (ReplayFast.packedGroup 6 0x652589c03d057e0a4a4e8cc23186a23744e84aef90821d5440788ef0eed2bb61d9879e94bb210443b85c09303265c5844861852e218414a49659356260245bc41101aa0ec44d5834c904711244114887866e13ae1d88b02881b0de41bd84608337066c41e8aee8337066c1e58839107a1a8a10ac51d0a4a159a0bec17d14b9067610a83130819066e0cd883d0ac220fc418838b07a620cc27686450e7e1c84393872b09d61aac3548835090612744b48571100a20540528689033a266a361c45f09fb133436144f9891613e427e8aec86ff1d544068a4283370e2c418819b106a20f4275820b06fe05b41c6838903ea13bc419873f0e4106e645988b683370dfc418838d0712066c0b681f2833720fc0cd8837107a15441e981b883370e34418838906fe05e40f98219047e20f44438699033506e60dc883283370e1c1be8389080a066c204820f0626112a45ec83f10362b3452a42d38b8e172422f41b98446259439f82d283370df41c587f1033606e2263c2730ae2131c35b42d3903612744b782d2910f0dfc0b6838d10620e241bf838706fa0e2c5708ac70fe220e414f8411069a03345438055112121be35188bc878f025c04a828e86ff20fc420837f0ede178c2f0883d05c50dfe41f83c702c220fc418838d071221bc420880d0eaa20c4434837f0fee1faa437c20703e90f1e41b8841107a1dbc477437f908220c41c3837d07160e341c483d306fe07cc0fb8833044620f4570873f09de1fc43b788870e422b4c1e3886f01a61ebc253817b13d1071e54b81c71531191e323882492cb0f2c10f8964962312bc4148ac4928305844a08836961f03342374b0d8bba146629685189617151426986fc85ab1274231848b05a92bb62b8860c94ff19b43654a698c82189252dc22303e526e623482e292ef28cc4bb499796a220e459d82c1132d25de3098976930b1f344e849659072259441b49778daa272427b474788de065c0c843c7906620e43a383c70ea108ae4bb842d0fd503ce54b8ae9153103b611480ed01e608aa3a3c83310721d1c24b84ff071e1a82235c46b08c51e163c987e68a77035429d4201840208640fd47838f061e1442646d38da6118a4b2c6770e8e2386268881b0df9209e470869a83370df40cd87d6880b2104202842707fd1f062028409109514ee211834c89ef296c4c28826893f2dec4c28a5b137214ec4b2849f0f8213dc5e547c396f62bb43e1491795da245a4f1ca5b130a278a45bcb7b116d144e4c28a5b0a2524065bd89008d6b2dec35a4433930a10ca243cb7b130a296c4dc84869153261452d88a889bf261452d84de895f2dec52d8985137212ba309c9850c2528464c28a5b142111de4c28a5b08ed111e4c2844688ff261423f46d594b61b52254ca5b130a12a2476ca5b11d9002e52d800b14d229fa466cb7b14b626144dc88cc88e72bb4239469b95da1a6a584cb7b1705299e52d8a6694cb296c5324b0796f62e12582c42308221f9a443c755101a1fac211834c8eff21043bf888707f1182e304860a96070354208834c81b7036c23749d195da23944e84b018d9e2a0257fcaa314da202257ec7370ad5213e3aa884e95f7125c3e38598915722ac26c40cb906a00fc065485d8eaa2172121c4610a82090c14a40cb906a032c094c3b102512be6066859a95ef06140608460955f190c2e284c280fb09dc38d404d80fa01345574af58a821c6a577c3c310721a8a106c20d15dd2bce1d8828c841b08344204af181aa166a577c871084603540c54899969e22645a84aed95da20fc63e881d18fd2bb663e843118fd23ae52d8a6711d51ff654887fc8ee703ac218877313252bae2ad86450c49071e30781c7106d2ba60e981cf08c12976065892a94b7296c0b78a5c8c3720dc5418a8f0c3524f6420893d07ed2b4e1aa886f06a12b0e39788429583012c2304a7d94be308a531c30d14f928de2b0884e93230c344c84a0d91621ef24f4c4610076298a4f3c253081e0d524e1c253052d264601d8298838b2a5c0e28a988ef303543bc494f864a10444a747798426064a22bc83f0cda1de422b86ca931f271c4e285110a1e21324acc74512b1242e4858985931e13bc4c8497d94ee2a2c32b49518fa22d7234ec40f064a1a74443877e929f0e844be493d91420ff246ac5cd0b9e117a0e5c541039627820c6c0d303191bee08d87648df315c437c86fb0651226e494889a8acf159c28c46918d22235423a44839066122c241855308be13341a0493b906e192c49d4651849e1944437835485972d941658b66927313645508ab487eb0fd41f781f48cab081432a485390a6220a03cc2eb00f20bca073c0e7018913664dc84d88f7b26e43de48019372200247ac9b911e912164dc8484915b20442e5888290a7232c3f547e38ac219142cc47df888a0dfa3ecc4310fd91e6e5af879a8b831704420475184e209b424b8ada8daf034c1b583528d4b2a943fe882b1309166e20f818a891f123c2cd437f93ce21a41bf45c3948a170c523466196ca1b5c5b346578d9e2a82317c9510c9620ca206c40d089512de32585330c090b0e6158c2d0f1212da047cb6516ce023c16145838b0622b42c0456b8c5218bc4264547891e169c2cc447d810a11f2275c30f0e5224e223cc26904ce1a921eec00508c50ed62e88936870b01d433d42d38ae2) (q (ReplayFast.packedGroup 6 0x2d1e1d68855149d2ce632184ac960f097c37e4ae9907e037c1b589928a4b06f4574451b8a4a146a39bc7370fa52ba6069872491c721c447187e695432a844004aa78c2a0f745744917906e206c48b49eb8fa22c1a340c90b0d0117fe26885fe92df01ec230460f86762772301c60f0c0525b65b989009297283441582cc8da31b4459d4681875a293a22ac83f0eaa20dc41f880f0a661a044f5896f0726115218ac97f13e60c52412c4d10e01193641c8b5105822d1a2dac5710b6a196223ac73d10321934412445588ea11544a58462929b25e4543474392da1d0a26ac83313662ce2239c47309a9234638088d10dfd22d6277862e893720dc32085c50935165632285948c13207c5ae455b8612021224dc8370a4e18244a644918c82157c248849a87b3156c1ec4535916a180a26ec4dd0a69253630188b5129916be5538b1a8b5b271c28589c489c716b42d7884c897f12fc26484e29683228c1fc4b1f88fe14da583cb5d15ff2dcc5324af7974222fa4f2c10713c92b8e20a8069031d24d64e3893513892b7e03586f2956323145584adb94da29d43da8b40957f2ebc5e042cd94da137c5068b010f350b1e41e873f09da1c820e5c085059a0b1a0e4c1cb0392278218ac31514892aee03181948b33122c2cc48f5867620c2360c01700261b0244dc17f0026226a10ac7590b9a0852461c32302d2230a28bc8f50a2d1216242851691ef23d447b44fb890a23da239c47309f5137623984dc92032c1c4804a67960e2e6a532cb07173112ae2558a66891b1234533480195762002528ca5114c90fee1fd8840889311244204a0394062102294c8770a511a7634e884095731a8c41e4ab58e7e20ca4b9c4ed07692566008897282fb0cb40be46538ca62562348c691107d152e2a58abe94230ecc57147758eea2bfa458c07f15ed0fee20a854307f503fe07f869910791ef645887bc92fb0fb44628bbc92bb19044ae49419356112248bc5310bf123ae0b9805d031522f64e389c5169a25aa0a6c83f103605323c1c783185917e641b84d10bf110d641f85250d2210d42b3486d97822e845d6482384ae22423cdca110f7910362068c2a8c8f06b402c81b48537205432340ff81fe0a6c41e84ed10650a6e3cd8835076220c441a803f053620f425387210e7e20ca3cdcadf10711dfe55088aa8eeb2d4c4be42c7858e1cba289cba11751136628984d88cf320f4394873f0e41112620785430efd04be20889ab07f103fe41a80ff020e04e4418820b007e04ba0a6c449117903fe41f814d0eaa203441a883d0d561e6c102883101fe1dd457040ff8eee1fac4a08b690846035425c883703162aa40de805d15c220d41d8810b0cf203fc1a64775906220d401f883d107e05343aa86ab101a0f4c419873f098e2d5458f877516de19cc27784e7058a2dac32d82230906208a3cdc83f029a2d9a077c40f0a8603ba0a6c14d107a1a6227cc9ab0efd0a9e36a87b4829b20d44208887107a20fc0a6852f106220cc41a803f16aa0a9c27382e2854f1cfc390830f07620a6a0a6c83d106231ac41f883307a620d401f8b55029a2dbc40d8a550c96139c56d82c5089213e20a6ca83106e2f2441a803f16762e845198aad107e20a45108493091a299c4758c3d106626cc4368b55029a14dc4d182c114ca2ce453d861b12fa222c47a8ab9156a23dc40084d90fa22d0c47d879b160e24044818b6f09ce2dc41d9829b061a2e2c48b82a71301245e5cd8bad1782245a5b8c55d05c5131e15184c6922f057c5ca851517522ef460483ed122d2dbe419873f0e420c3c1d8829a916322a436788b096db20f434c459589221652437c83d0e7e270439040ff88ba03fc43787f0963f20f4419873f007e14bc58f84e70e420c3c1d8829a96d720d41f584ea96d3295433e4b678eaa20343fb87ed0baa174c58f4b6590721a8a5b1c05d1355295641f881b0ce61d5c52a4b61899a141a5adc83710361344325853305c92d5e0a68a6496132dc45844917981a1acc48b410b906a082c08580ca89e313c41714a698ac229a25a9cb5315412c7e41e82e2932f265c58f47518c961d4259cc6d51672291a155c9c7138a0aac4b54b55907a20e4351486b86aa21ac1a74b5390562a0a59cca21167220d2450c8a10f792d36002850a82fb04140be46578cae20da5a5c6b31845228659288b086a30d44450834a8da72cec41c8b51058206e2330cb6516ce19843694b49867613d25a3cb59166902ee4e380bb13892d0657f86cf15412cfe41e86988ea314b43a84129906a00fc0944b3d816602ba59cc6d509ee20b45224655843e195233cc835076219e259bcab91001293e5278a6485370a6c1474b298216039a50cc2b914310c5618a8a46897712ec5944b3596de2c22599c8410fee17543f34b3180c61502155c46d0a150a6e14d828c854f0a9c15587f0858f0b1c0424b2f8a6e1b52596c6430bfd2cae0b8817308b91ab6356883c94c327845308860965317244e74881857209d20d7c881035d10362068c2c964f1b5453b4b258daa202242ec85d108121263ce869b90921a6a591cb4516b12c865b78b1f96122e52535c0f3000a29aa57fca7715fd275641a820513a9274652f8c6b13a119e633c883495ff2a045538a8b15fd2c765d484d696372ad426c4b1988c2150413a4b178daa29dc5454b158e5e) (ReplayFast.packedGroup 6 0x1c1e264870f0e0d00be0458035005d0b26268881b05912e4e35486ab1723156436c879e8e8f21042158841088205e41ff4505958e2cfc5a88b3b12a111ae41984d10e7e190c2768504877b16fc235815284c701ac28042098bb60822130c26304c20ef43a38a1094bb1aa43558a5c971f1d543df879e90a315443df879e88971694428871a841f083c2254b898f8e151a45cc8350aa20a2445c466990ca000c4ad42d18ae219a41684b87886220441fb4b8588c6182c30a816d15c505160348a588263120442040d1828a03440984b5384a211ec1744b418de201ac0504b39907e10b418f8ab293bf277c2304af78f7e1272553c8330446087c5a984fe835f06bc0d643f382de0fca4f1c80d04ca232c4414983840e25e40fe497f87da2bdc5df444f889e15f21f9c3f3110525de0b0852487fb21045a083fc90d7118439a886a89cb10c440d84e5106d0d2e09d8185069522761098982910b242c4bb419382c2081c0c944f793c613dc41a429d8dae223c14e481d8bb629a2218c431103a20fa379c6f304aa0a3a43ec835006e02623e4c2a5054616b441944ab8d9e25fc41b44a988221fa442044778956291424684931442287c43e8a4683ab22140ea43d984d20f62017c011005d05ce23b84a8825f04bc420406182e601820f3c34303cd0e6e13c839a81b3003c06c46b1967220ca14dc7c905350fde42086b107ed17f62fe88368c0309dc44e4535906e14d430046bd84821af230bc617154d226e007889a92b7256c5da4b47968e2d5a100c1790401099613288409707007400c81529703008c00f81528c931d143dd864893630104050412d86a626c409647478eaa20fa057c0af10751b5636a884083ab07540f08746955725843cf453d955614f25bfc2bf0e352cf6236886495bb0f4c3cf497792ee2a42431c839056a218c15b48e391c62102382c80d0e091b9641d82530dc926166188c69130921ce41f836110e60d72435c25110d5040e0de8102940f035420f8add15e1256e5db87ad12b526c650389b091ff20ec12988fe815f091c17540ad815e2cf4056873496fb18ac41a4b6784960d3a597c167010a0642585cb0b107d270e1cf89c28a8b134c2a2489d84b62272585c25914812c060b08117019a24aa56dca4f10aa2d5a548ca33106a287c42a8b2e9473081c20a816d147129660b68415143527b63808b670dfd177e41f842d14b1127e2ef89ce890f121c562849f10522e32150c83f054211823d8c461049e199231ec8d70f6112a62548b1a85a31cec36242c98e7e18f20a8c34902a1072e0de81bf03960b241688460939b20dc32182e487b314bc1ec42b1856221024a4c83d05c51c7e105871e8b8f171c28c402f940a00ba455ca750c362a4435242ed8d3220f203bc07f00ee0bb23bac25305e912a648588e71476293c53b84a90eea11e2446c9a30f791d4e41b86430ea512d625a84628f372a0c3cd47838f0630aa412c05d14690186006854300c222323fdc73f1049054e0a98855106918fe42085db0c7d1b562ed88828d97210440688828d8305ac20046bb907e1d6c36f44d9908211144a444799216239c51d8a4f0a6e1b5456d8a6d09be136458088aa885f0e944e643db90661cfc1a3c833085e10b441b84d10751059613c8164856310b433342a18e6a09641b0416582ca20ca14ec0d306d60d3a054c05d015105961588165063a27b441f4165856227b40b282b10cda0d1c4188841073e1fc41e5829d10262df20b2c2b10cda0d1c4188841073e1fc41e5883f02ca0a844098b7c82cb20f4336839f10621fc415c82bf0d821cbc27688410e7e1c843fd80350796087c1ed825f04b6269c0b287f516150f6e156881307b611e435d86cb0d061b6c4384b7d908228bc3c9877696ef14940294a3581aa28d24f8c8410b1227c21a6c0cd0e49068e0d1834c83cf0d140f38724856311141e5832502362dda086c2b1021a0ab21b1c25906c52dee229860a8d7b097c35e82ac96f31fc40e4872510862cc60698b3096ef0e7c1cb4b7189da2aba5b7c73f07512db612d881296d71ad4481492785721cba1cdc39b08770af43f8419d887606720e4c2b9057e07221d4c329075107364938142839307340e44b6784be140a170c54305c22be2287c9c70a1e271253fc57114fe118a2fcc83709c217e25a9c4d1106d174612f8360835321042e887f711c5014e397805308c106860d081a9032127c64068776868f20c45a9834713db2104517876e842306f410847858b7e170c50743c5808a0ac21a3c83316a61e14447824f107e0c7441e8b5309da1cfc390830f16da27b40748347107e0c7407483cb08461b6c36b89e900c606fc5b58b67078a10c44f84347868e20fc420879304550d1e574899313d20d1c03181bf16d51e1642085d10fee1e125b5c349040e0622108c1bf13d1063e42580850422063a5b4c0bd03112d9e41f80e906b927b65a986c093431dbc41f46c1906e1e4c4f640d9818e0364360466d907a1cfc276885683a320fc60d8687134107360e881cd08c1113603180a8868313442b8866d10361c1a193c327068215fa092c109024a0aca029c06300a5101e203844d0bf52d5626686fc96a70c9413c84450796046c4478396969b1bf4365871115292a7e41b842d01d206b2500c837085a28021d1ca75153e2c6a0cec3a30339))) (q (ReplayFast.packedGroup 6 0x96012883281970e7c4e5404d92c21a3a024c3b3073e1e7a012c049107607c40f681e909de0774026883d058e19b456388390d521aac01281a1107611a422f8a2500d62be44188937019506860f481f1009220ec0268841081e0fe416b833b106100961858253107a0c3c420840f07ee2354270883708561ebc0d084e9004a0a3c38d83a7057615040698b2e83432c3c06681a0809b013441c86a3107902ae4a28480813f108c20787e6809b29cc4d1890b11ce1234005883113662f2441e808b00922e3441d81f103d2077459d825305820c344e981d3143e01345a38a7b1116027c024883b1062074c41a84ef0769027e536841f00d223fc4f78a751156286c5d08af90a8601ec04f895b158e31a4206854108c202445178b5113862d4c4e2876f187a13dc60d8c090f6a1f0c04987fa813f20c4186871b0a8202c4032809e809b012441d883103a620d427783b51062013404a80491076074c41a8557061a094c4e981dd03e20c2c41e808b03d2210c2cd8af9083e23fc4f780ab0676150c03d822f1162000407d8ae708d615042308683106e1fc417b876f10e60e9c1308084809b20c4024883b061a094c0f481dd0e36013441880491076074c41a84ef0769013620f806913de286c026809e83a70c3401f892283230e7c1e58396825b20ec20b830105d101260248830821f09144114093886220441ff403d807a2a6a03ec8410eaa099203acaa90259012603a834718d6064441e810f11ce12340058049167e0ec450f8b4714f6222c1cf8c3d1066036c41c82c1074e0ebc4478b3b16a226cc5e48089011607c40f481dd174220a416389a3094e1aac35489d311aa138453688371506186c09784110d1a29d420282e10e8e1ebc60c8a8b171624d420684f718121f0a03ac83d0d521aac41e883309de07a40f8804903220d1c1d888350766077403a846908be1b0c26684bd06fd01d603a862b155e1b0c27e883707021a3433a883f0862131c10a40758116022422e81e903e220cc02480db10722cfc0c88347111e0ec416384a713a6268c1cf8c3d143e0ebc59d8b5103ba29b4097841109d203ec1ff8b8b086208e4069834518120f1c524807d14a601ec03a81d3106e2a54596407d985620f40878b4711ce123453d88ab14ea20cc39f8829174231ac005888b058226cc5e485411632165c2778093158e024419d885700fa20e22cbc711138a1fec27b88370f6a1a3460c87c28473104441989d303d213bc0ee88e91552062c035809515ca251412181c9133620bc4bb808d0472245c1ae4215842a29fa1e3c0630a822b921bfc41114790d1e02484ef076220d42ab839f10660ecc41e83c70322012459f83b1106a20cc06d8839058e129c277883d10661cfc5178089011607c40f681e903ba1914208837f106610b43a9834686ff259402a837f06750f1e41f87550d56211c3548683107a19243aa85570e7e0b1c40687270fda1fbc3e9856b0c72128a1bfc0cd15e906a641b80e90e95064602483b1106a20cc41e884112e601244198089011607b40f481dd10822cfc1d888350aae223c06d8839107a0b1c51784a70e4e1cac3b789d3107e250c0c880cd144e1fa41a7419188ba0644218880b10061fe43b983d301f2096c35d419190e22b643738a2481f319143444049907a20cc0f681e903ba036c41c85f910820c640248191009217e418c80db107207740f4808b011221740d4883701f207b441981e903ba032c0668b0f018e24ac2ab819301d615043f886450f7e093c2cb859d08c212642d5803b00ae024c38d40f988ba03e41e387f110860afc4934191907e1cfc1638ae7145e129c354837f0c1e03e419d80cd144e1fa40c8460f89de0f1c14789d30122210c5698735106606fc45888370ea62a54321881107510dfe0ab86c2809320cc02484a7058d01260f881ed03d2022c0448833107a17e41bf831901b620e430780cd01a61174124860104ba0f1c1478049107e024449e873f1699183e0c88423108228bc438876f144e183c41f46898d121672307c60108b90dfe1bf8840832307b40f481dd0316064455483c7012a092438d833b0a82023458745f9906607c40f680db107207740f4808b011220f40f284ef0822183c0458089106607b40ee81e9107a2cfc43e841101b620e416384a70d561aa42fc84690d862e6c0668a0b161d17e60f8820f107a20cc39f8089011607a427781dd08ba015407c83ff0fe2274c15c88c10bf1183e1fc83190c1e129c163460f86fe2de41078403106620f4066860f0002092441189d30e7e2b9c2fc4b7982522bd40c5845d04920f1a57ac46f12e62e6c505c1910316023404a8af48bf310c44198b7916ee10a441b85f9107e190c268852b8a560ea2460c8d5126d21f641a810b007e117407c828f094e0b1a1bfc83301b620e427e837f15ce20fc4cd860108d20cea422c4a7051d036e41e86a2818f031c06d474d819a282a2a7c54f0a31071e41882170c561d3405041c5838e07122bcc24d052904ae4608578806f20d401b887d108a04aa5cec35f0862220a5cdc0cd002e2cac2088aa8927b10c4406893c94b70c7c4ab83528c3311944bc41c59056186441b8003038a11822a9c48b0b4e154a4e6c9cd14b60b92560c83d0e5221ba25fc60b0ae212fc23140bf817e2b025ccc8410862206c1ff8179106d) (q (ReplayFast.packedGroup 6 0x222c1c144b7966e12121c1c743090900e601c80da860320dc54186cf11e1049623f88e6807300e441e40d1906e2a0c36780828073049401c8493091a26cc23f8b4701a229ec47b88ab0ffa186c5368a77136611fc4198b711346135429b887514650b9e41b8a811056020a09cc4d1103612da09bc24f0fe1049601c8493091a2ab427d80d112162d1a01cc6ad1442242c473848d00160b9c01c874d14f6222c47b861b115629b441e85c5144218ac53484ed106503460058a7b111500e6173890b11ce1234510883d024a20f417381371442155c50f8107004a242c473848d0016082c01f803901a220f41738383026d034653686cf02c229e444588f7154a2a3c54185db0c82089c419883b09da128c42e8573107e14641d880d10ef2132c25e863f0489049641b8a81125623dc0928adb060229b453c8a8f02722a9231fc24111f10e0e51089731065052e1d880d0828f1d5431f413991e6267c41989b3117a268c219413785ce242c473848d108200e441b8a81125623dc092883d11ce12345108adb060229b453c8a8f154a267c47989a3106622f44d98432824b29ec54786a480730b9c41c8383043e20e40128a1f020e082c0bc81ff087a110441e869912660ec406a87e10822017401c8139026e052c0a3819503821cbc0928a60860318ac2e28a6909da20ca173c90b11ce12340058a1f0416288441c8383155a13ec495888b14f229ec536874d0d9e0584083821f11e227940fe8a83107a02244a184ef02c2239c510874d143e0b9c1f5830110160cea173c5cb143e1b2c41f892f124e0b9c41d841f113d250e4208933925a22da497c26904ce0b8a2d0c48b0b41249e4208a210d52153e240854e870720f413d890b125e242c473848d001609ec493800d155a00bc1c18a33093220cc51d84ed15b629ec44588f7095a186a497c4fb11ce1234005800d111629ec5ab802f0e9924ae5408837001623c4445882b14da29e2493c8e7091a002c0068a1f168e29ec44588f70ffa00bc5488a76825704ac41a49238042008c00e843110360a823cdc83f063a1a32062c0e50189137e26f879a8a23271c28889c48b07160c41a4061802601820b8c1670a490326034841502e203223cdc94b0f3524261298a6291ff00540068b2b104923ee41d830d04a60baa423c7a5108d1a6e06087248c7b18f434d48f9906200fc20b80a091c70ba44db87009183008400c82070e5e018c0b08842917721dc48648b393fe07ca453c041007e15ea442c4d10e7e1bf243ec0d30e5e2a721edc3db106d166e034859a85632104208831f02ce0ac22a7c45f0a3e153a411cb351612226445940af815e20ea410c83b061a23fa22ac83f0f7e11522b1c8370c9614b42b1480f907e096c52044ad90661cfc256480b802a092445b480381ae0d3a095c12b0afd1fe64188069061a081c4fb47e984f2046c0c8467d96c220ca073c17701ce11722a3c8110cfa220a247c5471176123a332c253073e0c740d186650a82264230ac615038620da3f2cb5110720b0447e47c3849e1182057c30d015d146635584810a320b8a3cec979114d17fe40885fe8ea71174233805d09022c1451a474d946621542fa474391562cda1f6c3ed13022662365c80f0b961d543f240678032008403346c9910a202235dcb3d12b51a3e33b8a4c8d1b20fc12c836910e51a2641d82d9125d195e208831f07fd194647c88fb11322d72326c90b0a6d18e63df856115d9183e32b8b1a8beb28ec52745e78bce17d4280460384fa22422fcc41f0a4909fe13f8a62889720ec36484a716810e5605188210895067e0cf819902850e4e1c983950a0d165e18f89ac8b2720343f6459184320884425457982c2081c0fc44e98ca21cba1fdc6a305c620e423484c508b9032e13c80ca87b7192c26882e481072a3c5524081907e20c41fd8083106220fc0458089108224a443481eb106620f4420817f08d220c417184cd01021d3441f4081906e192c0408b0e8107022c044884102fe20f4277892906160fdc41b843107b613a40418a38810320dc034841502fe03ac0408a39032a172430144e99066192c218842d09d11526293854887f720c441f88410112022c49483fb10620cec04584ef10660224268883f108224a42a188330c9620f43a18a8510710fee41b842d07f50f6e277883710d207cc41983db044613441da82810546149c5c285fa89d31344172852707b5132639d8962861721040bc830a895b20cc32584ac87b720cc32583da81e31f1c07843bd8b860ef220bc83d061e1c821ebc3b3171d0f2e17b824d05d10f1e4f1884083bb2d4440f8b5d11f2276435a8a65175a242446989111782057c52f8c23186a237420984dd0d361e746188c1f181a0fb45de81dd17510f16419864309a22dba1dac4d10e7e114a1c0c4630c1613243024347906e190c26883d68617210421683f68603038c49942e1976a0bec5db42618b2616443484245907215041e883c513bd08e62a082590565085615c8578815f20ec0348415015d023e41c8b51011e23f20f8c8410bc21b2a0f6c8410bc61dba0eecb430c9a2e52012c02503ba2104195832d067620c20f4c2b9057e019a0eec025145e0774191832d0ede20fa0eec02503ba0cec41841dd86560c844d041b181a606c2094c83501aa04a2012c0250d590686211841111c5) (ReplayFast.packedGroup 6 0x26ac52b4aaf8fee1d5443b85928c6320d432c86310b7616021fec40f0a860ff233bc6770e761c1a440cc1914f91c2e56d88808607094c207870b0606000c5574adb85ee0bf442549299076094c1868928955f08d40d14975976a2edc17d830312e912ce41d802f098a2a74259478998122b6a1aec35d0f1230aa4d2cc091349297e604883f18361a1c5724775881e1dd252bc40f0f4d1e2644588d31752241c0af8a7d122a0d7454d8c2d08e61e24530866914bd23de52b88748def20fc074873f11ee1bdc1b84a4d805e20ec2a18a4c953b045c017883b098a150c5208a04934b2a744d288dd14c22abc23949d793ae17d2544ca6108e50d764458ba911a6241c1ae42eb90760c341754a57907a20cc27686ab0d52235449b40d981b2267a4e8c03b057e0a32278c4f115120b8a219c47f13ae10ca1aec91102be274206fc35d01be295a56dcc0d15b50bc641d8065060a0bc252bc46105fe295a572c91313a12b6e6048a9d134a237453084dd155f104c552c91512262a8e3438c1894bf135c46e8c0d134929466068a9c8a732ef429c4a3b9476294246bc8d718651ace3598c249227297c4894a9d94be3092483cbaf1785222e5d689068d971b2c445400b8016222a476c8ed11152466634891891cb31a4472482798d2209a54dcc6b12312a6663588e494c331ac413450180d614021adc6d906b521f600d887c89c71c24271407980f220ea46fc8df10752796133826905c5032e18e80ca87b309b41ec4311887e0c420d7c1af106d0cc6198883e89ef199427b427b850609ea017c00d005d08b64f2822c8ccb0eb4332437186e20d7a404c03f06d60da40568808843b20fc074899306ce0f441df82bb057e08740d44a4f82ce104458a49e1907e0f44530487f90fe2e52219c433149d26b63df85610f3d203e35a8904866720fc199880e86e310c4583887286df0dc41b7896a853320ec1868253053224a62a089e100ca04b242ec83f1252203c22e441b88ce267a1cec83309da1ac2062c17f018909fe129827e86230e7420d8311041d16fe35187e910710dc64b5837112690c060058300877b0ef450643dd8b7e170c1ee481f903e26b442e4a958c9a278a36bc4110dae1ec2116cb4f1072182411648098a8220242304a91951619945348b26951f104414e46d788221b5a53dc46705c529e654c8615152d29de01180210595198613982810cc10a9615282cf0cc11b4600c801b059508b657f86d111a101c6038822c87bb0f740a94a73898a267a534cb811179225601f830d04a6074c44a8af2816302c423541cd8c8e07321dbc3b708bd0a9e15384b094cf208c5ca45b5947616d24f1ca8313c620da480c90110562a82480cb27120129965c68afe94c72cd442e44f99082103c27c4a6195d20a8203cc253081e01e2526c99f148320ec186805f05d5279630489e4946b2ed41818bb691a32d0c46849e3964e278a513cb27054d23e653a88f891a3202c46849eb858227aa179c83b04a6103c17942eb9076094c20782ea942f00945564a0b93560d523fac8370e5e1fd24fbcb130d59228641b8a830d9e22824f6c41116ed27961608afe87471b3c1d149e3951612c6367893889131224258479b8a9615c21e1c83f07861e6a4ddc55314fd237e03488de9013052402280568f232d0c4044191864a06421adc45f06b61e423eac11b1375001e00387d48f972d143e544b3896607ca451c3a116050d6641f835911460d724a3c8330e7e13b43218946818303045b448178f76205a43dc1fd10f607e2330c661058220e24efc96d135a214a4ecc3ad0e9a288216ec855163e2c920c6cbb512b60b740de818c939720c4109803f07620e52479ca3311e50ef61de8b2491a32bfc46889ad91322d62374cb8b0dd22e324d0c21f0112225a4cfc02f08b9266659a898b8efe265209bc2b9026d07fe088820503fd0a4e15c824f052525de18485a48e9311141928396815320c410380a88397072c3a444e9837e1cd4274487f927226021d6c3ad149e294443f864c92cb262c16a494b8a82251601d871a92870a9c49c87b512671b3c49345b5949e275c23f4595964a275c35243318662096c07044e38e1a138c2da455f8abe1652497c7430c3524ae3268b24924f2a04592491b849e2202485c353111e0d3a0d1c9e70346285a480c83715061b3c47cca8b154123de41f80e90cba2e7223fc47f149e294443f8b1e91e7049451d8a510e9a288458f4681906a287c42a868091e31994593885514410e0e4768382896f1b2c3a1888b05ce12da473c6cb0e86222c30d84b6835306a441f4433824a10ca468cb7514c921765ba8a6690a72dd4480481f96e6299a328c81f0ca1202e40f8b5e8fa31f4432848098fa22d7a400caa310011ed65518b1a88ef11dc53c477988ee29ea005c477001512362468a788e87123453d46cb891a002a27bc4f70f691a9627b88088ccb13dc53b43ad92160eb232bc90b11cd11fe23f83ac8a9f21dc2a7463f84f219922ecc9df1071151e2a3884081cf02d4073419184f206422b9cb53107514de46889ec87b309c41ec4067803e019a168c657108109ee16782d0828f20345cc402f84f600ba082c1471081031608280c48a33214c42044fb8022202a265c4cb0bb2246a26ac73f16a90fce19b83f281b3045c06c44bd80722cec41e86988707))))) (q (q (q (ReplayFast.packedGroup 6 0x4744068a4100f2219c00082770656211c3cf86ab009e247c12e87bb10ee09b421587050a3628ac38980070605037e41e8698814f20d44198b03107a1cfc01684d1103618d416489c10e420c3c42b82e308ce17243fd85010d5a20ec12989d3014d03164198b5b0059029e41d830d081e094c175857305d20b5c18280d908c1013e41d8253005e20f408b8543149a1ab4171832b04ba1352018c837103614ac172402d81be10f42208889106620f439f8b03107e0f4418f80c5106e087c074842d0d1a197c32e8a9f0e96134c022814f005a041c0e6402d9606031441b821f01be222441f83d1063e10b4074874b008a2a7c5008833107a1cfc0188a9d09de067c3908857009e00b41878134806320ec41a8b0311ee031441b821f01be222441f83d1063e10b4074874b008a2a7c269843d0882197405683670cbe097c1df8a01106620f439f8703153a067c49f81fd0aa216ac027802d12ae0c1c10b82fb06360aa4018871b0b06029c06b805f01c9053e022883f015a097c41b82ed0e061c4410e803b00ae053c4ab830906360aa438d41358d5a1c6a072c89b10b9031647b8833107a1cfc41f8b0301ca0bb40ed80c5007e0ec40f5871f043e23dc06f8833107a2c0c0ed820b020e20fc18f843d08820f4438f893f075604d401f880912ee255a09ac21b08620d7c09a87e083d713bc044833b0e421304124884483b720f441980e509762c0c0f5833303b60cec4dc41db83d623dc10f81db112d07ae47b80df088a20cc07289a30cae287c1d68743107a12ec3ff873f05da2cec01c8b03058200bc414883f063e2e8455682e7166e1f440f584ef01121c8428289b30d5a0fec17184a712da2e2c234890305a223d42d782490c0219944e983e1044907ae47b80df088a20cc41e80e505da2cec01c8aad1346195c50f83ad0e860b9c59b87d109761ffc414883f063e2c0c1e88ba105e610c44918ae912d60cd441f81ea866b2e2c35a8903136619942d782d085e723dc06f8445106620f407282ed167600e455689a30cae287c1d6874305ce2cdc3e881db09761ffc414883f087a110458183d1174207ac5c586b51206081c1d589b304360da41b786650b5e0b42112cacb13c107ae112846905c5076e06f8b03005e20fc18f843d08820f4408b81db03d60bcc32e885d015a01742b442f381ca23dc4198b03107e20f406f8445022e08945c58aad09761ffc160882917420bb459d80390cae287c1d6874305ce2cdc3e886b512062f2461e86a316a2254457f896702be145452f42d1967620a45e48c3d174223444b3815f0a2a297a112c02f081e0c341298a730a86017c4ce82f50e221fea072cb0301ca20f441d88950d31086e268888505ca097c075835881cb20fc18f8b0307a2039432f825f11ee086c41d8833107a1cfc4d3808111ee087c44b40e5943e124c47b8aad01ca26cc23f8743096e0b9c59b8089011620f42778b8d107620cc268883f01be2f242228c3d0e7e2c0c5d08ac70e42215c5a887e5061e2cec35686a90d560fec4a886b50582131412989d305a6140457f80d912b60bac445896707de0bca072c21b107620fc18f88f701be10f42208889106620f439f8b0307a224fc112843115d2039441e869881cb0c3412982d112520394237835706be0efc1a2825f06ce02b44ab87f10d8a0aa417d89fa85e7057c28a8a5e85a320ec2628a4c844b23dc58180df043624fc41e88330ff6221412f883b107e0c7c21e844107a213141868a4d01ca0d5c1ac83e112ae0bec179421b907e2a7458141dd8d262d4206fcb0311ee05b406f8837043e0ccc0bf81f3140a0cec36040df843620f406f816d10661cfc41f8b0311ee077427a80c509de022419d86790e42129c01f84c1049224820eec83f02da0774218881105a1077647b8aad02da086c0f9821f1366049450f847f0e860b9c59b84b7107e1a1c06f883313462f24268883d10521cfc58183d118362e844e686fd0ff603ac12f835906d20dac4b586650b5e08942778679154e1c8459d86bf0d0a032c61e8c0903b9089647b816d0801086e47b8119022e2c0c10d833310ba0cec360421b906620fc41e816d01be23dc08b81190236086c5c58687020e287c2498c3d10522c0c60d8ba1155a0cd45e482ed16760eb416080390e860b9c59b87d10d6a240c1fe84ef06760154112896702be14544888a9b09ba298446e8c35181229f21fec8f708010cd641f88f7022e2c0c300899f06761b02112c4930e860b9c59b8aff12a218bc5a8421b89760ff456486aa81bf05b458188f7043623dc0b6883b01be0b6416b8a05107e08945c38335150d08960b6883311ee20ec06f82d905ae28140f9821f09a22c0c41f883d04461cfc017820703ea13bc54685c907f5086e41b821f066605fc19d840081bf23dc0b684b303e6086c112821f1066134441d883d0e7e2c0c41f83d1063e103c48e8b8707f210944e685cb134e03ac568825f00060d6406f8365060d12ce41f8b0311ee21e425944719382215a178c93508e2263a06fc83b107e0c7c20784db110a1fec12f82f10e6a037a581c839158d2bd61558664909b213432c88070ff513e60bc821f107607cc0bf81190a86290427c4ad196f62b42579cae709010c0e17d83028fff2b9c564417f822e05fc0f946338e5618cc3ff4aed861a017c0328a578982) (q (ReplayFast.packedGroup 6 0x2db443840a78812083a04ec4e7092901e6339870680b71cfc1a0404f903619da023c64f0e8a205a018c9d70759002661e88dc800f20cc47b8b03000e0bb4018821f107a1cfc00488350e3e00b641a810b01b1002641e86a9001223dc5e48833000e0bb4018883d005a1cfc0bc87df043e20a45818ba1008e09b4052886f158e21643958685009e1c7c0be80d8809f2cec01c82c116a223f435a89031036201440688151346195c61e88f7155a287c1d6892f166e254457f896702be145402787a5181226944c78c0d09ae2ea45ca898113c626cc223404f901a30f460488510ed61d9c0624047805a002440d8431106623dc1768031107a1cfc00381790fbe1aac263821f16060b040178ba108be11a4023883311ee0bb4018883d0e7e001c0bc87df0d56117c234802d0012206c402880d102a268c5e4821f160600bc5d08aad009e036438f404f90b21c4459d803905821b642ac86a316a223f422f8469108e195c61e8829143e013c1d683b30f5224bc6048079131e2cdc5c589510d6a2bfc481896711a6057c4d28c0d09ae2ea45ca898113c626cc22340478d6e134c54f81ad0366306406e8047143e036438f404789a62cec01c86ab0db215643518b5111fa117c23488471036201440688150862268c32b8bc9187a2ab41d6892f166e25444b6809d0f5230244c780471366111a023c0471686260440f805b06b902762ae845e80b72e545c5854300b6280a023c9e3037e0f72004c83d0d5223dc0048833000e268c5e482ed006220f439f81790fbe1aac21e8441043e2c0c017802d155a027426984cd09a22a7c22f8469008e036438f4047899a1a8c22f8469183213442698aaf098e1cfc3c28c3d058220a45d08a1f014e0ecc06f8b8b0a860c3403c805b008e295a06fcb3b0072195c1d6892f166e1f445a8895112da240c60488d315fe259c0af89a514fa303448a84d715362ea42398b9514c2260446e89e3186a30ac616837306ee24d44d98446814f157422f409d90660bb4018883d0e7e001c355802d155e2c0c017868f0d6e1bf4229809d04da119c25d886f094e1a1435680a7143e041c01f83b1125a0a3a053c00710522e841768b3b00722c0c1608b5111fa1ad448188f7006205e43ef802d107a20cc263873f0f0a268c32b8bc9187a2ab41d6892f166e254457f896702be145405383b31812269409b8c0d0556135c5d48b951302278c4d98446814f30f460488510eda1da4062409d800e23dc1768031107a20cc39f86ab043e2c0c22f8469013a00fc053871e813b20cc47b82ed006220f439f800702f21f7c355845f08d200b44df85590db2211c59d803916060b043478b5111fa1adc388870d155e131c3c289a30cae2f2461e802f10522e845568a1f075a24bc59b895112da240c02783b30f523024469807917162bfc4b3815f134a303426b8ba9172a26044f18653131e027206cc03f014d031660c8c2d15c902764d9844680f3150c1868aed0ee9013e22f851f0ab21b644238b910c661eec3184009907a1aa447b803102f2087c0168009101a10c40bf893d080219d4080833a801323dc0188179043e07cc0838a1f0fbe001c41989a3075a2f24249883502fe0bb441e802d098e1cfc61e8b3b00722c0c160802f10522e8455687850012134c26684d1125e2cdc3e880c509de022419d872113661304253809d07663024124828f0122271422389e3009e2d0c134880b13be2abc481894111a62e2c57f896702be01e44c086a2813b20d404e82690f7e2e42062c8f70062087c2bc40798f12135c5d48b9500f22e2a04ec6ab08bd002647b803102f2087c0f98107143e1f7c003883313460eb45e48493106a04740bf82ed107a1cfc61e8b3b00722c0c160802f105200b45d08aad0d1e1adc37e845316a223f4004826904da18d428f8a83125e2cdc4a8896d12060274277808906761c844d984c10e561a1457f89ab0492259c12e815f00aa14540628b910f761ecc318409d91ee00c410f857880130bb459d803916060b0400388f7006220f4016868f16a223f441986b702f2087c0f98107143e1f7c1d68bc9092604740bf802f10522e8455689c110de129c34286b51206013c233890d0976281426089ab0baa2a0c4978405166e254457f896702be14542bc8869136617945d08829187a287c5e489a30d1e1cfc22980c50d6e027441a852108da09244e9870d131a229c2c0871b051e090c2dd85bd0fa60af415d83af001202144bd884a813b287c4148ba10b5a1994545809c818b0ecc062813715ea2a2a062c3b30f1204dc26b81c510fe2ea204ec6cf0f1224e41f6404f8d56117a018c2ed000e00b45818833106e134440d809d020e082c01f883d0e7e0b2425d86ab009e117c01884690756029e1d881ea813b20dc003802d106620d441e8635059212ec355845e80f3150c02d8940800f001c581883b107a225434c404f906e13bc4e083ab0a620b92003c83b160623dc062821f02f2029c20780df005e0c3412980070766274403c82d705b2150c50280d9135605fc07183e10c8e068c2a082e9009e0a3203cc83b04a60c342078a4100f2219c4d581a2800f001c581802f018a20ec41083e91602150a027c095013a188a003c83b04a60c3447b8b03005e103c06281790fbe087c41a8833107a1cfc016817f03e613e40778543149a) (ReplayFast.packedGroup 6 0x12ae5288aa507be12ac23940d987ba0ff406c44b78f3e1aac36c44b38a3a171a255ca6107fa00243438c19131112763cc88af0939110e32288d5098510fe4a8899514c60efc21f88d3171a24444148442892b30c424a443f96420eac16d843e892b24540048494888f298c59083ab05b6111a250cb8d164112561f083c708e511d64f28ac888df182c23185270c0911b6618842487572e841d54453944e055a21fc8d3122210fa223c8d302be111a219c96707be057c219847281eb29b407a81ea888f29f4489841307fa2a22221c967087f0f7c0af84dd086729f41fe8a6080b70a0c167805a8063195c01880ee885f23cc09285b4885730dc54c4009986e0022212cc370f99104e61a8a98881330d420943fd986a00221f6cc0f183d0fa660688d887c330f442443df987a2a6a1eecc3d12310f1e61e853e877f25b444543ab90a6222a1d0c6b511150de64b6890286ef25b4482437390a624121b8c6650ff90dbe59387fc86cf208c5cb4343966a2e5a108c9b1106103d61a180f48233046442041b383660842183c3df060d0d6e270835a86c7008c43e435f836627a219ac44506690d7640684e482ff05fc42043578d5620f21a8c5950d9105d60ba8b2886971ea4319434385f623c21a0c7c508e90b9e173815e866b0cbc1794333873e15bc3ea432b865e10ba191c24d0e150c8643b854a863727fc0654315848219c2183c6f30de10c0e247854908c50bee21980ee85e709e421742eb943e0b32173c6bb12cd031641f8c1b0d0e244406242e5918a25fa16dc513120d0b4630a8986855320dc325845483b727cc0ed42a7849e0a9a0e8c0d508222aa40e884ea854f0de41a8429984be09d2146c0cd02d211ba13bc5ff106d090e00c801b048908e641b845f09c214b429a421d907208e4230421b90221fea0d1c1a3106d07f639a836308c107c64778ad883d729b450f83ad14ea20d427b844703d507b6299864b0b4107ae49c89f314da250c49c81db89560f7201ec107040a03541d8803d03b5073622281cc83b7081406a841102da26ac45b8aa903a31f0c069882f1215073619287e8836b1dac3b684d483670e7c13c824f05720a5a02fc15f00bd01d619288351146253c0aa83a101aa10440b68111040a01d20d7c7810cb10536162814c835b2d444a841a98d2a21020d1c5dd0ac5067e16280fc829f28cc0a7417f8eaa07b40f882e282fb107c44f41778696246a0abcaa1126620020a7c835143e2154495414393322e5209ac7c70aa2123a062cc090d0e031208ec2d705b227fa08cc4810a8d040660786b281eb03d408082a7139213da080c4b101e9017e53e805e81eb2a04545883712720c544a140ef8cae2762071c8ad108101463bc861a800f001c420883d00a2038c3b0883315ce037a071c83d000e014452e40df91762bca028c0df107a014441d88950d31017e61a8c0d183e017a06fc839158d017e489898480a3014400380e480a3001c02f833700a2297441e4051907e017c06f80e9000e0cdc28c8431013a23dc19183210676014206fc05f066e001c04e883680a3087c44b8821035e014450240dd857e2642062cc0d186a074447287cd104e11ca04ec8411022146202fc05f013a30f43c9409d80be20f40038841018a20cc04e8af2818b038c59d80071082017c60487630ec2037c16084bd107a039441f80c501d20f443438c1b17922e8450f849311ee2ab441d8b8d061a094c4198af3158e270439f84cd16a21ab41b888fd13a60dac1d686b512b6240c4698911123211cc41388dd186a29f40af896715fe254459b892f0bce0372071c83d0d31017e06f82c111ee00bc0038841097a20f4072883f018a03a410f83d10d0e306c5e48ba100be287c2498aad0a3210c440888131566264c12d817703e6191c0da81ad03521504269803b008a050c07a80e3007620f413c839f088610fc55a814f0531038e61e86991676038c18686ad0e35038e41d8b8b10522ccc0ab86a116a2023c60486b51206234c488891908e6209c46e8c3514fa057c4b38aff12a22cdc1d6892e818b001c41b8841107a204428c876301ba1e2c06282e281bf20e4563409d899a0272062c837099e20442e588350aa217f42f585e90b02161c2c5866280bf001c02f884101be20f40ab80e301de1d840628101061e21bc419410180760afc38d86ac818b001c4208ad701de20dc072883f07a204643fb80c510f2001c072883f07a2210441b81a9119e175457940ef800e2972071c839158d017e003883d01ca306c41f8b8d10762e8406f84bd167623dc08d8c3d143e124c55680e305821a1c5e4805f181203bc0808ac716a223f435a811d08460b6c06e8bb51206234c488891908e6209c46e8c3514fa057c4b38aff12a22cdc1d6892e823b001c42080e5107e0f4441d8253061a20cc5798ae70e7e139c23385d5099a14043568a050dee0ba44e9825b06d626dc40987008203001c42080df107a0394071805f0ec620ec186811d106e0374171878b099e081c03485f30be2179c2bd84ef094103be41d800710822a14502846715e5017e41f83d11076094c186811910f2001c420851908622044409883704b603a40bb8a05132606b40d4805f00a227441a188fa81cb21043aa83c681c720f441c86a281bf20f434c40dd95aa210206cc82708e50316420816f02ee))) (q (ReplayFast.packedGroup 6 0x2f2441e8007146621545d081771066268c32b80ef0a56239c30d89e3166e193450f83b1032a20e45a887e505822dac469819b088210f41768b3b12a22bfc4b3815f1366184c4e389c50f9202ec28680b90d72244c1ef847314c2035420883fd14b622020cdc0070e7e15444208a331366184c4e389c50f92143c288850d082206a441f87bf093a283c0a38805102a0cdc5554177974220ec0058b8b009e001c4148aad179228cc0bb883d0d4505de41c8b5105820bb432b80ef0a562cec473861b132a23f459b8b21045a2ea426b8176832b20f43514177975230241d0890711a613d209ac83d0d45012e54188370a6a12c201bc5a5006d002e09a8a21092620d4105882b171620ec0278aad108220f40038a3318120ec4419804b148a291c5c185b10b6e20b42d985b90e320d0439f864d0ae2268c0c08a3b0a56002c1608ba103361fec362883f1836201c18f86870aea05dc3e387510cde21ba0bbcb5113660dc459b848501e224e40b682cf1502104406a86d709d22aea078cbc911fa08b4078412793460d42025c833026a20d41d8810b1442124c01f820b105620ec5568841107a001c51985f50c9a06040d7893902da2c5c5408129082213ec06a80b50676049c02e80a9032a012c0cd872f107e0da412c8176835f2ab40038a33026a288424985f50a5a1de4027883b0c9a0dbc59b8485106620f44148c0917162f243288ba116d6234c0cd883f18361a1c48883df08e629841fe8a7d02be259c46882ed1675066e39f84bb0c961efc47082c9098e0b140cf845f0a9612cc5664181907a27f2078c3a112ce03c209ac007136623cc41e883b106612ec09a82c1009e21545c58aad10822f245198c09105206044d18b5103561a1c03c8c1b05da2cec01c88fd02f22cdc4a88aff101e234c48883df08e629841fe8a7d02be2e844b34179863e10bc1b7864d0c26066c50f40798e7e192c2a887bf1036016c0bc807905a906ae41f8a5502f1066e4e389c515960ec405b86d6830320cc4f287c70ea2117c34f415b890a2f24328815a82f31efc2a884bb01fa26fa0adcb6b11a624441ef847314c20ff453e815f12ce234411681dd167504d641e88390d4503c64698446809f2104192804f0a4203c441b813504f22104222817907ee109c186839f04a60c4413f89c30736112415d811f0b2207ca09ac83d10721a8a078c04f01e2020408e40f19082013c22281ab16b620ca027c841088a20ec2c08279009e20d41d28111072e066c07888350222082c51f80d7066a20fc41e8a551066279425d86d908be0b142e340f1906e05e441a810b04922d22027c841009e20dc2228135009e20dc0788841088a06a209ac1a9107d03c62908b3b000e21540278aad107a210441d8581106e05e4222840501e2287c249874d146619344f18b8b0ef2186c5418b171202234413c8ba1073e04dc160882900722f2460c8135107a1a8a09acb5111fa2dac4ca8b21157e2ea40af851509ae2d2c48a8007146620ec42a8829171614844208445155a2f24604842513122b1421588bf09ba1b4c530846d185630b43c3837b038a25ac50689b3134622a2078c39f0aa205e413c8445007e0444100815b0e9207cc41983c904461cfc263855d143a154c1488a0f05761f040a3404f9076001c2908b3b00721604160804f16a223f4415885510522e2c4208445155a2f245198135107620f400385510f7e03c44194135907e306c1798687143e2e84249864d16d61d343bc836f166e254457f896702be145448881a915022c5c49c899516422ea426b8b4b08261374530846d18122622078c81b0c961cfc02d8964809f001c09a8551107a22d439d858110762104222804f0822196c0498223094a258a027c007026a1f1c41e834b06821544222818101e220f439d80071036013c299854904f6254c3a781af060503c641f831b0c020f94198883301d6192c0784581907a20e43514521907a1a62067c8350a42033a2bdcb1f0a3d13661d58b2109b115ce55982a089b30b6c2824471907a1cfc238411d9082111410384d902da04722b7c8770fd911be1b78371170216c445e42cf86da16c458b42a3906e20cc25681a313810a0616782a30502192c23743218642117a1edc8370a4e0f6c0b68b868ad320441da45638c9612922aec5510f7e12720d5c84102f20c9434e83f705b20b5c0d588b28a9712ec07e86d8884b30242124489891220d22a4c63b0d1514fe20785430b2d047608e81f48a6b23cc5198835143e215458f8b168a6320a455f44db8c260d421b6c9b308fe2a444194351936620cc5928a6906a10dae1b5836d0a9219a2212c3e9085611cc53084db08490ef64ff81f6854b29dc15280f30779002e295800a8a5b1de4005452b80621de2217c42f0ef1147e51384b1124e1ed2079ca770da203ca0cfc7bf033d050e0a18ba88943259c16d88290941121e24388bf1706170c35d8ac489ef057c27b429b8e7a0a6a28eca7b1355146e4b3850489ef145427b40d99226294406c4513943e1ef2223c91102be111a282c8d302be130a223ca7d01b30f7c1fe8a6108e500260048a5118322a9434380d88867298c1df844711a62e344888829086500265a5891507ba11cc4138ab7001113e63e58a6689ef302425544f582be12aa272c82906e5136e6188aa311ad130e53e891301b1) (q (ReplayFast.packedGroup 6 0x39641f807301c620ec262844506360b6452040e390722b1a06fc8d312ce057c059c83f18361a1c2614073906601cc41d800b107a2b9c059876101bd02ce039883d10762972039c00b00e620dc2e589bd01c620cc41b85cb107a2bcc3258a250bda09da039c07301ca05f441f409d907a1a62039c0e5107e1a1c05982c100162ab425e800700e602720b9caff09b104b653183ab0942141204ec83d106a30245198a1f092621542fa877901ca306c5e4883313662c7c1b78b37013a20f42e985d505c5027604f8b510fca02743b0876315e611c44e0890d099a2cec5c6895115fe13644ca804b0bce26f204ec83510aa28cc50f84930bea1de458f836f166e30240728c1b0d3202742e08b3b00962e344a88995045a136204fc83d0d4501ce059827904a60e7c06e80e5107e0c74188830d001601cc00584bd155a001c41a88551466287c24985f50ef226cc58f836f166e02cc0b987e516a230240728ba104f2094c1cf80dd107e0c741e182c118362f242e585d511962a0c0258af3045618244d18ab312d6256c3de83791646234c53184a102be29f406284d717520d0c36982ec80e71e4c28c85c1013e1e8c1aa8065025a0d9417488b105f201cc2c88161040505ce41e86a2816720e418b40a7873e09e41248079053e1fc203cc0550492180a005c00b00f2029c41a8025044d029e005883d106613b449b85cd0b9e0b8a04cc835143e0b7203cc833001620f4053826909da09c422180db1072210441a803f04da17345758217004a026403c8b3907621ab434c8395061e0b1a053c83b001620cc41e86ab0d521b0a04cc0070016158441e883b0f7e0264012829b1066029c16384fd0d5618ac46486270c5a0c3c25b82e30db220d40e386ad076614bc2b3803f00d61c742f784e3060d026604c800b107a210441d844510661ab45b280a706562df204cc0b3106a00fc1058007107e1efc0058561107a20ec04c80251066191405382c70e7e13f433688c9061e0d5c25b86ad0d520b8c3c583b3051e120c21a83d904aa15c42f7844a82b70ec409b86ac813302cc41a803f0416002c41e83a5022220cc04c80db167e20e401282c7061e169439940cf907a1a8a059c00b0c5620ec41980a7907a13b44fc84fd0b9a0d5c4cd408186260ebc21e80a680f3002c03c8835106e20f45b8883280f3002c41d8833004a20dc2e2883d09da27e425d803f041619041d8849b128e2794163857113360c3c13886ad00da08e42f48306809f20f441c86a2801701e4005804f155a001c0408835143e21540598ba105da056c1608a33092617d43bc861b166e239c59d87d1107e1a1c60d8c09179220f43518b5112a2033c219415b907a20e435140cf952a265205dc9d10f6102ce05982c1009e001c55680791466002c41b8081143e124c41a88550bea1de430d8b3711ce30245418bc9107a1a6459d87d1019e2d444a880bb0f5a2b2c5d0837911a626cc025899514c612840af84ab09ae2ea41a1888d0da502ee5568079000e28cc027800b0102287c249883510aa17d43bc861b166e20f434c8b3b061a094c0598833019e2d444a885510f7e02ec47387d1058221042078c091792103435689b3009626545d0843318320c7c3ae83b3009206d425b40fd881e1e9c48489aa819f20f435140bb93a61ab2059c83d16c9020641e8081112a1a62040c83d16c901e641e800b017601e441a88950d3101e605d82c1000e20cc3258079171a002c420840f04a63024415804f155a20f451988550aa2134439f8ba102ee2d440c08a1f09261d343bc852d032a1a1c18f80fd183602044d98b1f06de2cdc24287e5035611040678bb5176e0b8451a836b0e2e1c544f3834f07660e9c11a80d7117225d4193804111b602cc35d40cf9082001c556804f0016287c249874d0d0e0c7c5198b1f10aa1de41b78b370a5a12140d588890aa22f240ad8b6b1272234c29a89111502081c1b183df08e629841fe8a7d02be259c57f895116761eac35780cf134622f40b941ab8aa221544208bc906162a041ed8b17127210fc0788b3b12be21920cdc5a70b3103f62a8864b0f7e14cc40d82c901f906562a8864b107e29543df8533103603f62ae855301fa0b4c1da8380830320f400580bb112a1a620bbc83d0d4502ee41e89fc80f33024415800b061a013c5568841179220f40038a33017620d450f8855092617d43bc852d0c9a0dbc59b8485106606ac03c8687063e306c0408ba102ee20e45a887e505820604220843d05da2cec4a88433132a24e458b8a810ff217dc1588543015a177a0c0cba1107a20d442a882b10822f241858a8107b62c5c49c843f16761eac24485710ff605b45c341778c960d041a585510f8e125c57d848f04f6158c1cc87b9051212fc284884c8177002c0c082ed112902e65198835143e215432689e2806f20f4171886f08ce0c3c05a803708b9002e420800b106e2ab441e8007146602e441a8a2104160ec4249864d147602ec4f18b8309f604a44ea80d5082202d402e8a4f049e0a9c50a84eb107e0cdc3df86910a5e147205dcc09179220ec4148b8b155a02e451084930016001c519804f0c9a28ec47387790c362cdc32880bb16a208b440788d310720b041768b3b132a2c8455f815f0956135c5d08ba8817720f435140b9907620a4604800b106e2e2c0278aad1082) (ReplayFast.packedGroup 6 0x26f4477403382a60a4c356402d819221040198855106a03540038205148e29142d985b908461fbc3f982ed007e0ec441e83170aee20e401686ad0526054c509867a8193001c42a883500ef050c03b407f95422cdc4aa8833155a132c5414077906a13ec0da4033906200cc41d8069000e215441a820515e205bc0b6876e806720ec418830d107600cc03b883100d2001c41f8855106a08142db8b8117062bc406a8a07083e05bc0c488371022185c1f988830bfa21ac3b18761099e01fc22f819513dd01de418800710aa20d40b6889c806701dc4188007107601a442a8835108203242a18033061a20ea03bc83b106201a4003883f10aa20d410285b717022e0c57880d5140e107c0b7816d031220dc42088110c2e220c1f985fd0ec61d8450484cf08be01dc0cac465032904ee09d88de824f298c4ca81270efd0a6e30687030e0220fc12f84310e6a0c7c36f428f89de13b431142818ae2086a13dc83f07a21a32128c25115b60bd213bc5db102221c2139c8370a4e18442fd4271822615340fa40df94da037a125c00d002a2532036c83709a201b211cc4ef09da1002079c8d101e62bfa115c9b309b503ce079877e845315044fa40718e121ce4306406f828e20fa02cc0c3033201640378071045102de2088a33143e2c7c53688350372215427c88a109be271c4e28acb0a1a02dc5358a0d01322a040b882cb14662c7c0dc8855164213e44ca88a109be2d442b188bc828f1efc0a3849d0aa625a206fcb21054a037a10bc007104a02d2105cb890916066c2d385531072167c1e9883f01d6096439a8358840718342e88702840320dc49d84910d9a13820e1c2230c8a196a0bcc1c305a220da069ca2702f102f605e80d3121507b63e384a5091e13220eec27303d9076e42088110da906be41b86cf150629b4092848d01a206ba0e7c4ef09da21ea060c007040e01a452c881101a6107c2cd8189018205bc0b081cf0bfa220c267841f066e12045b3861883a7001c41841c796760b0401c88fc838b25e451e845c837311fc51988550af506d61038835016a04a20d7c47f11f106ae00389790ea50656003889d049625e20c0c7f9005625e41c2846082fb05844ed416982d22be20bcca6d1542076c0ab417394da049424688f3115628cc41a8a1f10aa2c7c2294143882223fa05ec0bd0d35042e41f82a10e6a28441aa40e394fa038a07ec22d11322bfa04cca330131038e209898908da038a072cb6b0a35038e530847281bf2c8c1608b208157243c055409f92a220fc3438c1b132a027c330812c813f25445c6883f0d0e306c116809e81732dac57f80de813f26541d0817311a61b4417380b2813b20cc27683c480e70e9c21d406d877219fa032c54d0c8a26ea025c4d7164a050a005c0410afd001e003800b00e62b840328025009600fc10583b1112a20cc322883d09da1fdc16384fd15ce0c3c57986ad0d5214a40368a430df20c1a039c83b00ca012c41e88950d31019641e88390d45013e222831a8097002c41e8007106a25cc4194007801620f4003804b0d5a1a6435586a903a62abc41d404b800e002c406883d00961efc3aa88350aa2012434b869900e61ab435586a905c62abc2b784671076108c186825301fa24244e9801f10660194505873f099a238a025c83d10721a8a01bc83f085a0c7c559894b0ae5001e039883f009e012c41a800b107a001c05c8833013a2b8444a8b8b167628cc4d98a21163e0ec401f820b02161a1c21788f30582306c55684bd17921cfc5738829005a268c2378b370fa22e845b586ad0d461aa40bb803716a209b44a88ac90a522bfc541836d12ce183c0af89950e822c844888ba909ae2d2c1fe83c708e60f846188c091311027641a883b013a2252025c007001602e4419809d1676027c5a88aad146601cc42a89b311e6012c41f883d134605e459b895110521fdc604804f058212f447e8ae70d0e0c7c60d8bc90d5221dc48682e31592120419081a315061f6455988bd0c26278c4ca8a6306e6234c4888ba112ce057c53e83fd078e11cc1f08c311312135c5d48b2106862e2c36988950a25012e604804f0582002c25e8007106602e404f8b5111fa027459d8ae7107a1cfc42a883f0d0e28cc4d9842f11e6306c0398aad179220ec5c6830d04a6225450f8b1f06de2cdc4a88aff0d5a1aa44e98877009621dc419873f167220dc15181a30c96134424589c1076e19fa025c95b01c62e845b58967011213bc04588d302be0fec4888a7d099a0ff41e3847307c230c44c484d717522c844ca804b0c96204414083a881c7002c4198ae710ee013c1608b8d000e02e404e8b3b013e2d445568855136623cc519842f143e2c7c1b78b3712a22bfc41d830d097a23f441e873f18362f244ad8ba116d6259c469815f122229f41fe83c708e60f84618898909ae2ea4590899500961344408854f0ad20a04273867d0a1617da05ccaad000e20fc03980e3066a20d442a8a33143e124c2fa877901ca19341b78b3710521114005827902ee0c6c23380cb023e04841cf8687107a0b041978c1b097a2f244d9847515c220dc54180b9167604dc4d1842d156614fc3288791174205f441e86a282fb25ac5c58aff16d62d443de8967037213e40af88c5117e1d0426b8ac512222d2c1f6846d186210242398c090c7905de02a824912b1)))) (q (q (ReplayFast.packedGroup 6 0x22e489810107d20ff461883c707c211ca03cca1d0b22110432d406d800220c402a8601049220fc1eb87f080c320c42b285510251015e41888750aa21a8c41c86ad006e03b4570873f00da0fac58084411062230420881710a8200bc03080790076013438d805d082e21744cf8057101a092412e888480f300dc0768ae10e7e01b41f58b0107c620c4460841102e215040178061040e05b45bb89e1026e093c08787551422117419d88eb0d4e0d1426982030c0e1c4414c406d81da20c4460841102e215040178061043e081c0b6857903f608e40448117082e281426089ab0e36043c5164061843e20c41f7805507e215e4580833a80af2b8441880ed082205c446086a31072150439f821f040e05b411c828f08820f8c1f783eb0d5a018401d80450e36013402e809b140a015c124889110b604cc4d4406181da000441884111182081c0b68b7713c204dc1d98b8e809b230420881710a8200ec38d83090102081c0b68a49031606ec0e08085046a0f040a88072806f00dc03680db107201343aa8763107e0232026c001106201b443a8557082213b410485db10221fb43f78079107e0c7c14e804d0e8a1c8436d821a809b03b40368001106221d42ab84ed041220442ed87ed0fde01e441f88c301b620e40178411040e05b401283850c52022c2b5804d12c2116435586ad02ee09144cf81ab04820174475841704220a8201bc0ed082220c441b817102ce01b434c84ed01b620e439f84170d5a081c3d785410e3600ec5bb8037066e1d545854037800220c406d883909da1ab434c80ed02ce28bc1038411082e05c43d785410e3600ec5bb8137076600fc020806d10ea155c5088049006e1eec3d980610fde01e43e9844f0945023646188310d5a0b8c0bb841a8117116c39b40798c52155c2768649108e2bf43e9406d8d5a022c40885db0ac201e40768699082205b406d88390c8a00944188207070a01b425382c680db0aa4208831f053a150441889cb0e3620d401d8461041601b203bc077106901e62b0808b01b620e4322883100f21d543b1883f05c61ab43c6846702ee030c0da407980021a6406d883901da104441881710ac2022c460854102da13b440e8645040e01e42b088310c7214cc3df8b8f0d5a04dc2ce80530ada06dc3bd40798d5a01e425382c68117000434c80db107203b44188207082220dc0b381711182150404587550c721ab409b805300761c6c25382c681171a6406d883901da1044418883702e223042a085610d5a022c41b86ab0d521a6441f80db10721ab40bb80ed082220c40b888c10a821d8c240846700ea129c437408b80f2129c1634079907e0c7c01b871b142200ec36b4075907e0c7c4fa871b08ba00ec05485de809f04ec1774001800220dc027883d11dd013e4198001127620fc027406f906613b414f406584921fc2030c7550b250006000883280b3287c51989a308f100064188325040e013c41f844500021bec02c883b00c2203441e84c702da1114037856103fe20d403287bf0939018641e84450386081c0b681f500ea044c2a980a70f7e127202cc83d009e20fc39f8059002206ca02cc445040e05b40768ae3000201842228013023e0162030c061001a048402c4061882a05b422e854300c20694201405983220622000c207107a03b4027883f01160224000841500d21cfc0d981c48003009441e816d0fbe01d4027883f088a20ec02c808d000207cc089819d00f21cb422f4059840e05b422287df00b106ce1868069082a005c02a803304fa24c4123825f05ea1c443824079901a135412f8078833b20f441f880d098e14bc3af845705121efc38e4191888a00940c889dc81db001c418404f907a013c35188388197156c0e54059811a0a8a027c6ad107a05b41978445106210442df8207000e013c34c883c809f05dc06587930f1e1e54027811f0242119c044805d11d60b8c42180d7161a20dc0d9877d0a7e105c5148059124901b639f806c81c3001c46080368153001c4608734814f1cfc4d74059882201d4419883b011a05b41038445032207d4090832500ba119c05382710446066c003883d1446286c02c83e7018620dc1108a53032e02a42d1871d0a462522054c83d0e7e20ec0ce89af107e03844c9825908c200ec05680a88187066c549828080b305b4003805d144600543ce8403047a0162053c839107a1a8a046c1d9014e02240278279088a022c044833903c205b40c880a7150e001c1cf8411019a23a43a4828d03aa030c046823f01d907665638838814f0e7c13c808b01120ce40f08445072e022c04483390632029a03ac00700e906464188ac7107201bc41d841503b205b4003806915c620ec1868279064a0e7c12989e701ba22c4174406f80de20e4463406f9066078c22282c70f261e3c0c88795044620f439f883103b2078c0f284450df60c94065841100de04a20c8c8371022292c36d80cb0322080441f42a390f607cc08f833a8543035c095429f906e20cc1a383c4852721042c48264832b1a0c4204189840e0ef20b1c1630699054e462853c81bf20d442a8a1f09261d34519864d0a3d03264ca80de803f017456140198032007c0108052815f088c3208982806720ec2a180ae805b20c4016883d0d3100b642a8835076200fc064802d01aa0c5c41c8033107a21040038193106e) (q (ReplayFast.packedGroup 6 0x1c351883900860904356885702661c84103876f061e20fc1e880e900ce09b404d884300d6098c278854480cf20e41e881a515b210c439886470119010e09986a310721dbc41f83d1000e20c410380670086090c356409b907206fc0de808d8a82251410e40679072096415c82ae8087058c2548b76806f20c409980370d4620e40b2883b083e1dbc0fd883e806f1a8c41c81651076001c3c98ae70d52151c0998837040e10840b08066801b003406f811305c500a646180a7133d00360148205106200dc41b88310d4620e418c80bd02b620fc014810306321a8c41c81d9001a118201bc03f03a604140ed81ab004a041c41f83370846026c06a808c805300dc01480df02260b8a014c699036a035441886a31072056c014821303260584006846116ee108c0d08b05119e0cdc559403782fe20fa006c175076227dc1248037001a119c0ce826905c500de0ba80e7008600da014c831036a084c01f85610d4620e441b81a30cd6190401281530eee21c419b84230386056c1d880d506a61c8c0538249016a1f84046854108c202fc01480a30d5a0c5420b420382be038a100ca6d09261234068882917422f2441b86cf1506193402585f501a62c940cc895512a203cc4b341b3979220dc3678a8310522e845368493091a034459b895115fe259c0cc80571642265449c83ad12a9067e25382c6822320d4088812881770f2c41d4033817620c200bc8c3063a0cca008c011002e00ca0cbc26b04ce067a03ac0751061004e009824a828b081c0038144825b06cc0cb83dc800304b400084328303001c0c0406d836a01b203fc3ad00fd00de01f803683ff1a6441e40a9815220c2046c08d106107f61158830838b001c0e2411d80020472004c191001100f6003803c82c7068c0b141fb8c7e20c20fac1a30f4106960d181a483bb0a0c0ee41f1910e2b3a0aec42d02b9030641880c1108105a6003816883cf001c51141e5800e29220ebc16d0002075a0f1c00711d1078600384b883b3001c4604193800e064a0eac0071471034e53680d283970e0c3f240a9907e02a443941c3876214ea09cc1390a661efc2af84e08273190c09c85330f7e1584248859d12e2117c21b84b481eb28cc30980f4836f24440cb83fd036706cc2394007800e20c20dac007106106ce413800114c102f605e8840835709dc42041a9935e2102071c00101c506960f8884083472044420419d83562102055c0ab108103c600080f08333000427b419780020f7a0c8c0010955036600080d88313086c4204177800206a20b1c7f51081054e22a884082a30004158414b80021d1a0a4c84f108104be000812e827723bc4204133945e2102090c00107fd047e3b088408227178c420410b80020fe2080c0010ccd03863b1884081bf178442040c38cae034424681d314d902f6000817f1079029e418800702d62092050c41f1411026e109803f02961f841d881490f610006000883c811b284c226408b81d20f445bb8525004207f203cc8330e7e13343b884ff0446225a025c4930bea25545e48ba1105219340254075840e017404480a080db20e41608b51167620dc3678939132a2c8453688a10da620a44be4057974220a458e4055943625ba01bc4c1016a29ba000c0ed1062000441d806908221ab434c86a310722084186825302da015416c89ef040e051403d8229038900060008832804f081c0b68411017a2d8c50d4001800220dc10d81a3001f1aa4171886f0dba127a000c0c3000203b44188037040e2b8403088c1082205c4040816d0a82003c3568ae1004e11a40098075094e1aa44374027800200dc5708b3b106200e455680ed14da015c519847700ee05b4208820700c223040b8854100da085c50f84930e9a22ac59b87d105962f24016807908ca009c4fa830d15722e2c5a8895115fe022c1d98b8f107e306c34386710482105c06f84e70c9a26542408b2109ca229429882b302be097c4148ba10a2a269c5d488a109ae1b4c5a588bf158a0fb424a408b95c22ae45a888310d520c3425380ed00ee230420881710a8204dc3f880ed006e000441888c1082205c4230800304aa25ac5c582cb155a29b402b8a3308ee124c3a688ab166e2b8459d895115fe00e43e8820700c21b3c5e4816d005a20a4326886f101e268c28f8763132a2c84298815f0a2a026c0c580d706922c3461589b315062c4425788cd0a7230240454079806e00044188ae100ae03b41038061118210440b8854100da0cec59d8039155a29b4519847700ee287c249874d11562cdc3e882cb0d9e2f24016845d08ce01744758a4901ae2e840dd81c11052193457989a30a3e1e441bc808d000220c4103806101020ecc1d38a11171e03841848078811b04dc3f88c0912d6094c1a488d3062e26cc5c58c2b12922d4416680b7045a2c34369853117522a0c0a984870119003e007883100ba029c524400f82020c34184885f0d5a01b408582070822003c1968163051a07140cb8097112d042e5378a870676117422083e307d6188c021821916ee04dc12783b3074e08d45c7808503ce042c51184390fb62b7a080c0750d59030e41c86a2814f20c4103808907ea188c0cc86a680eb03b4418820700c2230420881710a8201b40b6871b00ea00ec3aa87bf16ee012409b409b8ec620c403586ef07aa1f743cd408d89ae) (ReplayFast.packedGroup 6 0x20ec20f8043159e20fc14e8aad17422cec01c8a1f092629b42468c09106e2a0c06886cf166e1f4402781d904a60c3413d846113a61ab2027c74d12aa1a8c49c8b511792027a022c83d00460cdc01081b51076107c0218acf107e0a745e4883100d201045568ba1167600e41608253061a287c2498a6d091a30245c6816b02c2130454089d312b601140418b370fa202e40d68ac6808b2a5c4f981830141010e41e86988083081c0b440358d5200d40d24037907620c41868839004220d42ab8215008618844534023823e0384011403584ce07d2010c021044e20ea011c4f300190086010883309de29c2010c02110722b1a010c83b112a20c2002c0370d46000641c86990002056c41a4001808a00d434c88390d5a000441d8b8b16a2016401a86ad10721a6409b87bf07662e4c000883b02b6093c2ab80450572001400680ed00be11ec38782891066067c10384cd052a01042be80210246013a010c24f0042104441c802302ce2c641a2818b0c3e140202fc241014a20ca02cc83f04b200342168855048220a40e38ba116d60ae459d8a7701da059c208813702b6093c03983af063e05dc1b483b3143e1c845858361046e264c13a830f0e4e1cac51983d301d6061c14a82010c6e11f40208341025616a44268832809f18e41448337025610444014045806a20e434c82b90d561ab40008b8b10762d440108023009e000441d803510721a6415c86ad001a0f4c02c88930212048c12b883f0fe203fc1d9855715ba12dc2338411008a11744fa819f106501661e9883905721ab400282b510c6126402f8058809f0adc2ec810d021220fc3f8806705721fc424c8829038e2e845b58b3b14ee0034076804f05721fc424c8829038e2e845b58b3b14ee2ad43588833033e218450f8499001a03b40d98a17027e18e403c86d8809f28cc027863910aa07c450f820080cf20d40f8863880bf20cc32287e30e7e0e4414440598d32056c41a404f8ac2257201ac8390d320ae43568035009e20e434c802100460904390830f06bd013e15b8109073e1fc201ac8390d320df409b4001801a1054034830d00b20004091818502aa05ec17a86ad001a2cfc41c82150a060acc01a88330932150c23482e3099a1dc2000c02310720c340108b3f06be0034076883900460c340218059167e0ae4126805f143e2e845a881c7167630ac53b80210d9e29b43568215143200d41d98001001a0c3420a8069049a096408a883f05ea150c02289ac80032c6428182b31366126423f86b1150606bc027895512a2000419b83b31359000641f835901d202644c58000809f09340768073009d00065e4831f18323024000405f849a0ae443086ac80b3010c0068839061a03b403484150d5a1a6410a8a19006a00fc14381a7106a155c5088337009e0bd42a1806902ce081c1bf4045866e0112027c069082a059c17b82fd05be042c08082330462063a021c00d061a03b4034841502ce013c16b82d9049a0ba40ac804304821ab442b8295006a11741038af8808700341868069082a0934174811502b201640068839061a01a420a824d05d206140ac804f05b20b5c3568699052a28640218035076611742b08add066e011202cc2b70d590116066890a80870df41c58a18806f003407682070055006e0b3841102ee0544292801a8057059c4f6401b83be1182006c00d01be044c171400d801a20d40038043106e1b3c54186a316a200ac01b8855143e124c3a68a6d091a22ac519864d01a6182436585170fca2f2441c876f107e306c022876f107e20c4021883700361a8c41c841f03b207ea022c83b17160c6441480fd1676302440782c1132a1a1c4698b21009614c402f40438036068c33588830f2500ae00d8793001a20d450f8493006e1d340038a6d03b620dc54186cf12aa053c3bf401b801a20d40038a6d143e124c24680370e9a22ac5e486a316a220e441880431076302420f802b0d32076c59d81c7106e2a0c160830d0d9e25545d08aa102fe027c033801b003a0162015c00d106a001c418811f0d5606541038acf107e1a1c60d8c09008620ec0348b8d14da287c249848d006e1d34455885514661b2c2ab8bc90d462d4441c8025008a1874326883301a6145c3f286990f1a2cec0cd82c1061a254457f802b17421aec0724059906a21544b589b300b101164fc8832808704cc18c8b3b0d462d440068835000e00dc42a8a1f09261d34536848d115628cc32680d312a2289c4148c0910720b0405e8831038e2f2402189bd03b6038427886ed17162e8405c4043981220e4160883116a2071c59d8a6d106e2a0c3678b250efe265453184e511a602cc0af8ba112cd00de0068007143e2f243518b51107200dc41880430932011441989b30cda1cfc57382c71676071c0998417073a0b043b781af12a202344148ba1181202e45c586e90dd602ac3f3408d906e1dbc160883b083e019e418883b00d22e344a88c090dca2e8405c81610319010e0218a711065010e03386a31072010c41b8105107e0f440ed80e1066e19ac4de8423034620c414e808d01361cfc419409b8e5a266c35684f1099e1b9c41d82530e02274c4f7830504390236163883280cf1a8c41c8043106e041441f83d103b6038433589bd034620c418786ad0e421af40d284f1099e0c3437f86e11075010e0b0821f1062))) (q (q (ReplayFast.packedGroup 6 0x2d945a8808f026e1504061802508c21fc459b8b8b007609244a88b6b0e362bfc469841712ce13bc0af800900ae2c844ca80210d0203bc10b8654804b01a412980dd1585005603081488017002c41e8aee8017002c4188207000e009c0128089082223ac06b803d106601dc0ee8045107200bc00a80af107a1efc5c987a90f4a011c0088831098e0b2440d84d10e7e2794507807106b62684139403d800e10444188207004a23ac06b8089107a006c013816d001604f401e844103f229541ad826905c500f6418883d004e04fc0a080451072010c35682b304be206c4428832804b20c41038061008a20e4013802f107a002c3df8025028204fc08b8a05098207fc01e89ab082205b4220812f024203ec11d82ac807b010c01e83b3096d00964198831000e01dc41e800b00b6009410380451072009c02c82e30eca175c48b405b808a20e44188027005e26ac0038411107a006c03b816d00160044419864b03ba016411c81f30242131c10f843113ca134439f84ad141e1b64203826080b320c441e87bf08821a645c9804307660b8c234803d898201944cf4029800e050c01e4027907a002c00d80291065002e008882904de09b40228b51107214cc3df88311812002c51988331366192c479842f107a03b41a0801b02da139c39f805b14da306401682070cf21c8409c88ab17922cec0e3872b0e4e268c5568b37058201dc03089510a922bdc3c185ad01ea2654531837311a606dc53e815f0a622c841a18b8b0da62274175400b80b205b441e834103a610442678011103609bc233826d008a20e429988311066192c273873f00b621bc56085fb095a0ca4283830f0e561c9c0bc83930816163c2c68875005e1c940f081e508c6009c066806304e613042a087a500161c6a02cc01b183220f41a081d3082229b460484cf0022206c414826f08ce09b40228b51107220c436781670a4a20cc4d9886f158204944d1830f0e562cec24682c100720764040802f0a8200f44d58a1f0d022c040a588ab0982267c38d8ba109aa1adc26382490076097c388870d0dba1a14161846104ea132c03f8375155a03c417881ea808b20f43514029832e1b643df864b00220b24263814c804720f434c401d971620c406a81d4803705b418f80ed082201644188081040e2a3c022801d005220c4103883d01da0c7c00e81d100362ab400888330e7e26cc03b8a8f181201141608411061e0c343908b8b09de0e1436b873508c2223c145825916762c643888bc917420044414883d01da29b4092848d1346287c1d688ab166e0e0c3e88b6b11a61cfc39084e710622524351855516a2254457f896702be064402b8b21016e2654011829a805300a45c58069098a010457188f5070a1fe42fb81810dae150c07b83a704a100a600d8aad107a03b453689b3024a123400888331062081c18f801d03a2287c1d688ab166e0e0c1768b3b0fa200b46048829174201142088bc916d6234c02f8c0917922e840768a6d024a123400889a3143e0eb44558b3707061f444148b6b11a620c403b8045063e1a1c01484311036306c0db8a7d02be259c46881eb044a06e2014c4d118122f245d0883d01da29b4092848d0022268c50f83ad11562cdc1c187d110522dac469831f082201644188081008a0b043438885076a1fec014825f0e2207ac4e282ab015a246a02fc83715060084216808b12aa234451989670d4619340af806d032100a60088829107a2e845e488d112ce057c48980d9025a015c1fe8b2114fa265460d868f16a1008e2688020803b006c556883d01da29b44d98125091a00444d18831008a0c7c208805900862a3c60482c110522e845e4801d007625ac17d88ab166e1ab434c86a30e362cec5a881cb061a25445c5802315fe234c4b3815f0322015c590899501ea07ac27d8028803720f4419802509da006a02cc16d088210a40904043810210440e481e31662079200dc83d0d321ab40228011106220cc0cf8059107a004441982c70e4e1cac41885610d461aac354804508220c7c00d8837040e13842358643008601bc312816d08a21cd421888071032206c0498773109a27840f781290f6e03e202cc03b16fd006e07688310002006a027c8c3133d011641c8134808702c433d4037907220f435140339072036a011c379077e20a45324021906e2a0c1d14011802220e441e86a2802320c441d81b500d2107c021830d04a627bc01080110d12008c0b68207008201ec0e284c10451008e0108831028a20ea010c1b5106220ec01080c1106e05842fc4021804600840b788830346058441b40219066008441e81b51062010c41d8253061a1ab44e9895b00e6008c5d089ef167600e41608a1f092629b4246841f00d230245c6820703ce166c03d8055179208bc06b8541042a286405d82ff075e062441b8a8301a21b3c04285910066285c5638091166e26cc5a8808f134627144a886a516d607ac57f8a0d11a6259c36984f902be0b940044033808620ec418830d14320ecc0108835107a094c4f781150aa2284437a82b7006e08dc2bc4023836a20c4021883b061a094c4f7841f00d20cdc567883f053a081c020804500f600cc01184c1050a01d2011c83d036a20ec20f804310620c3412989ef040e0114011806913a6015417f81891065008e418883d00460cdc0108835036a) (ReplayFast.packedGroup 6 0x20d40dd807313a61fc456183af07660d14006883f17260154019802f10660e3c37186b6801b224c1e7832280131ab43518699107220c403480610011000e3518002801320c40058161040e001c0118ac2800720c400586ab001e007417186a900721a6441c86ad000e0584103801b003220ec5c58003106626cc39f80131062002c5a88839002a2ab40038a6d024a12340688b37001a00240e38ba110522dac20b8bc909de057c3a0801700ae265c01088f308fe087c50f8107112d005e60d8b4b0081004e00b801300ba04dc346833d067e062a009c8310016001c0b082070e36005c01d801e8007002c418800702c201340158423079a149441c8833000220c4005873f002a07640b082070046018c00984610e42000c27781cf00a205f41118af6803320c40058839003a00e400d800702c2081c1868895083e094c2cd85f9106a274c14b80530ab20cfc02487bf0d19003e00784e71065003e13686a9001e0c3c4378832801f003c01a88390032006e418800b05760ae415e82bf000e058410381d916ee1504211841d0832006c019859108621e5c41f4019801620c4007869910721ab40038161040e00f402d802f006e0e3c2118537003214941af801110661b6c39f8720807b119c41c80179062002c41f8161040e001c0ec89f50e361d6c01d868d16ee15cc211815c801f20c40058839066e015401e80070d5a1a64346800f00d22e2c3c98011181209b43548a6d0cae12344768017094e21bc41940179062002c00a81d9002220e441f84670d322e843568007155a1c6c01d803f015215cc12f825b0862135402789b502e6005a01ec00b1062076415f80a90ae6097c21884d51065003e0058831000e05841038ac30efa00ec15f84170e35002e41b8833107a010c008804500b200f4005800f1081011641e88370069010e41e88370f2600d2002c01114c6001459088d305b6057c0214017979220fc3438c1b105212143f28045002e2b8202fc8310626017a031c831040e044200ac01510650186518883080bf107410740158016005202dc00b0b09016600580e080ab002c5674035801600d2028c00b0351013600582928097002c0d240478016068a022c00b01c9010e00584c28083002c062403d8016062201cc00b023100de005807c8067002c132402f80161dba015c00b13e100a6005820c804f002c09d401d801604c200dc00b0fd5005e41c8b510019004e253872906bd003659d89ea8017002c07680771061002e005883d106600345b2400b8002002a006c1cd107a03b4005844506ba05b413c839f064a003441d8027082220c439f84c70aba00a453f82230c96000c0e788370cf204dc015400b801a20ec41f801b0016004c0b2883901b5004e00d8831088a046c0098016801720fc00d8445107a03b441f8177106e0074320854d005e2cec5408a6d146611dc42a801b0d0e0cbc60d800d107620a45d08b8b082220c46048bc902da024c0f6883916a20b0419a81c7143e002c5b5864d115625544698157164a24444a880f30012057c071804b14f2027200ec83d107e05dc41b801b065e10440b68093001a20ec4188551003a22d455e81ec803b2ab40178b3b01da20fc0bb8a8114da28cc23b88550d0e006c60d800d107620a45d08b8b106230245e4883916a20cd40e38a1f00162dac32688ab12aa234c28f8157003a2444116805705b6080a017c83d0d3100a62a88146801b20f4014800d064a20c40768069004e10441cf87cf061a094c56980cd006609e406e802f106220f4006839f04fe1a62017c5430eea06140b68054805300a400d8001107d00a641880690082104419281d7023a0b5c19d4027840e20c2011c39f026d0076536851f01910036006801b000220fa006c00d09da20ca005ca1f07590026414886c800b298c272400181da20f45b28009106200042a88076800320c40058837001210440b8883300021efc0118077093a22f40168167040e00642a086cf146626cc4798051150629b44aa8aa10602145c59d87d105822f240088829134607f4309877f0f220014418812716a2036a002c377000a2ab450687cb0d462ab41608b3b14da00445a886d306ce14c40cc8ab109ae007450f88cc800b004441884ed033e00143568944800b0014418402580422652000c03703fe074c0008009107a002c41b88310822081c55681670f7e2cec030802f010200a450f802508ce022402e86c1096e079c22083b3037607040138b8b061a094c3eb4027801620dc0048411106200444148ba1007229b4249848d01a22cdc3e8817103b20b2c41e8b6b03662d443514025802220c441b882917422cec01c81d314da124c24680d1166e1f440ec841102e200bc10382cb107a059c4d58b01029613044cf86a316a225441bc81b3171601a418685430eea013408780548003033c4198009001600940058837106200240e9841102e21d5c3ac808702ce004441e820700322cfc2a0819f0d5a1c6c01d8000804b28dc4d686ad076620dc0e98167002220c4208813702e2081c00c8b770a8200ec0cf8290800300040154009959e0094004816f0b0a1dda012c20710610056276800c801300240bf883c801320cc0088829174220c400a8b3b0072002c41b81d9181201840038a6d155a2b3c3df804904ca1ab421181b1059620f45e486a30e7e)) (q (ReplayFast.packedGroup 3 0xf443438a330002003c013804b1062302460d8015000e29b423b883905822d440e38b3b005a2ab45e4803111562cdc4a88005132a147c41988310016011c0b08207139e01ac3268029143d003e418801500122e2c00686990d4620e45a880030d0e0f4460482c1038e2cec556800714da28cc23b80d1166e25440008c1b179203bc0074011800220fa007c025000900360058831002a076400186a310720f241dd86ad000e0584103839f07121a641c6838700be032c0fb8843012e02541af86c7018e0cea004c0091062002c003806900060f4c3568161040e0044351869910720c3420f859b15e217e4421825303d2) (ReplayFast.packedGroup 0 0x41e800d0022003434c86a3107200245c5883b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400081000840800000080001000000000000020044020000820000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400081000840800000080001000000000000020044020000820000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400081000840800000080001000000000000020044020000820000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 59, 77, 86, 90, 101, 156, 175, 203, 210, 215, 228, 235, 250] 0x400081000840800000080001000000000000020044020000820000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j10.mp hpred)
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
