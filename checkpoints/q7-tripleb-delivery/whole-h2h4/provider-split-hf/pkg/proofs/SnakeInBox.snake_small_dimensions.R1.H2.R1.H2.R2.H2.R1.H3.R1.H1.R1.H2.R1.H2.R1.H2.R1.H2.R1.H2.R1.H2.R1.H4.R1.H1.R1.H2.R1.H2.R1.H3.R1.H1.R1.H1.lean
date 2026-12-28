import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x176ee65ca)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1be17c2781f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d639471863)) (.fork (leaf 0x10f18d) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10416f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722c454889) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19631c61883)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1f63cc758db)) (.fork (leaf 0x1e22c4578ad) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x2b9)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de39c63867)) (.fork (leaf 0x1aa2644a893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11e88c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x18624c41803) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 56 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1558fa)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe61ac33863) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d2394628a5)) (.fork (leaf 0x16224447889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ae35469853)) (.fork (leaf 0xee1cc31833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d21c434865) (leaf 0xb956b236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021f43a83d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2023fc778bf)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ce1a433847) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a473869)) (.fork (leaf 0x13225c4a889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1cc33837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1de2bc5388f) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21bc35867) (leaf 0x120890))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1de3ac738af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1962ac45883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xda1341680d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1538f6)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe619c32863) (leaf 0xba15426845))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e639c718a3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c234466851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15e2b45582b) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21a433865) (leaf 0xb5563234))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1422744a88d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x110a1f)) (.fork (leaf 0x1822c4568a9) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2d45689d)) (.fork (leaf 0xee1bc34867) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e2c45782f) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b63346588b)) (.fork (leaf 0xe21b43282d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16a2b452825) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11e23445883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x14620c11803)) (.fork (leaf 0x1722d452895) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15787e)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xca18c22825) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ca31452865)) (.fork (leaf 0x340580a012223846010) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1da2c4568a5) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1822844e821) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f636c6585b)) (.fork (leaf 0x2022043f879) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x5602c)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b22844c889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e43b875) (leaf 0x129822))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3346288d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2744888d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xda19416825)) (.fork (leaf 0x1ee2e45b897) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1528f4)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1021842e851) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d639c718c3)) (.fork (leaf 0x15e2444780f) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021c437869) (leaf 0x123816))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1f63cc59873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1c634c61883)) (.fork (leaf 0xe21a433865) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3ac6586b)) (.fork (leaf 0x11519b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3583b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1622bc54831) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x63e)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16a25449815) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1de2c4578a7) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac3284d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19224444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [72, 87, 7] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(finish h)⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x15687c)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1c61cc33863) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1da394628a5)) (.fork (leaf 0x1a224446889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d62ec558a3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1111c5)) (.fork (leaf 0x1d21a432849) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1422744c821) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021fc3b83f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x85)) (.fork (leaf 0x16e2d459833) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ce19c31827) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1d239c64869)) (.fork (leaf 0x1422644a889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be35c63897)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da344668c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1141df)) (.fork (leaf 0x15a2744688b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xba1540e815)) (.fork (leaf 0x17e2e45b897) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1548f8)) (leaf 0x1722d454839)) (.fork (leaf 0xd619431843) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x11318f) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x124818))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21a433849) (leaf 0x11b806))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d638c6586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1be3746d89b)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822c456831) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2d44e83d)) (.fork (leaf 0xee1a433847) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21dc39837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e2bc5582f) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d636c6588b)) (.fork (leaf 0xda1942682d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1131a5) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15623c45883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x15222414809)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x18ff1862e)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xea1a432845) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a62cc49883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e636c698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12681c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a232463889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14e29451883) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x12622c41803) (leaf 0x12e82c))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x6704e)) (.fork (leaf 0x1762dc59893) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x18e31461883)) (.fork (leaf 0x1ce19c23827) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1b62744d893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43a869) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d22a453889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2744680d) (leaf 0x131832))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xee19c1b827)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 63 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1776e75cc)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1021842f851) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e6394718a3)) (.fork (leaf 0x11518d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x108a0f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d22e454889) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63b4758ab)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822c4578a9) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x2bd)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1aa2744a893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235462895)) (.fork (leaf 0xf21d439865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b234464889)) (.fork (leaf 0xe21b43582d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13224444809) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2d459895) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1857032aa)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe619c31843) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239452865)) (.fork (leaf 0x14224446889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61dc39853) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x10e1c5)) (.fork (leaf 0xf21a432829) (leaf 0xba56d236))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c6585b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2d459893) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xee1bc33863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1722644b889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1dc33837) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc3384f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x10d1df)) (.fork (leaf 0x13a2444688b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e6f52a6)) (leaf 0x1822e45a839)) (.fork (leaf 0xce19431823) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10d18f) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e234466851)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21a433829) (leaf 0xb6565234))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1ba2744a81d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f23646a899)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1161fb)) (.fork (leaf 0x1622b454831) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2d45683d)) (.fork (leaf 0xde1a433827) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c69897)) (.fork (leaf 0x1ea1d432855) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1de2c45782f) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d63346584b)) (.fork (leaf 0xfa1b43284d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10f1ed)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba3546685d)) (.fork (leaf 0x19623445883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12222408809)) (.fork (leaf 0x1ea2e45a895) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x18bf102ae)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xea1b434865) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1d239c718c7)) (.fork (leaf 0x13625c49883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61cc29833) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2c45688d) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce35c63847)) (.fork (leaf 0x1d61b43582b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23b4758cd)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x20220438861) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x5a034)) (.fork (leaf 0x1e62d459893) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x202304588a1)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1101e9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021e43b859) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x19a3144684d)) (.fork (leaf 0x1de1bc3384f) (leaf 0xce595242))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c4748d1)) (.fork (leaf 0x1622a453889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2dc4b837) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 62 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17aeee2a4)) (leaf 0x1722dc5a839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d639c71863)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a233464851)) (.fork (leaf 0x1021c437831) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2b45588b) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19a324628c3)) (.fork (leaf 0xd219c32849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63bc758cb)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3585b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x10ea1b)) (.fork (leaf 0x1e22c457891) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822f45a89d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc32855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2c45788f) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c23746a89d)) (.fork (leaf 0x19226444809) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11620c05803)) (.fork (leaf 0x17a2e45a895) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1887092ac)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xda19431845) (leaf 0x1d239434865))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1da39452865)) (.fork (leaf 0x1a228448889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ae324638c3)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1c22844e891) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021fc3783f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x102159) (leaf 0x87)) (.fork (leaf 0x1762d459893) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x10a177) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023e4748b9)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x121812))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1161ef)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2b44688b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722dc53897) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x181efc2a8)) (leaf 0x1722d44c839)) (.fork (leaf 0xe619431843) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da39471865)) (.fork (leaf 0x12223c46889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61d439853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762bc558a3) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21e434867) (leaf 0xb8569236))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63ac658ab)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x104a07) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1622b448831) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfe1dc39867) (leaf 0x128820))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x10d1cb)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e2a4538a3) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15626c45883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 59 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2b5)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1d434865) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ce38c63867)) (.fork (leaf 0x13a2644a893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ea354698c5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10e1f5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1d232463889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c629451883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18622c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x73066)) (.fork (leaf 0x1e62dc598a3) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a631461883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1b62744d88b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1822c4578ad) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x122894))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722a452889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d6394718c3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x105603262))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(start h 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1776e72a2)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x10aa13) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e6394718c3)) (.fork (leaf 0x11218d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x10716f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d22c454889) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a631c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622bc56831) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x2bb)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de39c53867)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d232462889)) (.fork (leaf 0xe21b435865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x18628c41803) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62ec59893) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 56 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x184f022aa)) (leaf 0x1f62f45d89b)) (.fork (leaf 0xd619c31843) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239462865)) (.fork (leaf 0x1a224447889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1cc29833) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xf21a432849) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d632c5586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021f43685d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ce1a433827) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422644b889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x112a23)) (.fork (leaf 0x15e29c4782f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3346588d)) (.fork (leaf 0xe21bc3584f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x130830))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17def42a6)) (leaf 0x1822e45a899)) (.fork (leaf 0xce19431843) (leaf 0xda19426845))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e234466891)) (.fork (leaf 0xee1d439833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762b4558a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21a433849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235464859)) (.fork (leaf 0x1f61ec3985b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1141fb)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xde1a433847) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2744a815) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d432855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2c45788f) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d63346588b)) (.fork (leaf 0x1da1c43682d) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x10e1ed)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba3546689d)) (.fork (leaf 0x13623445883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x18620c21803)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1578fe)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca19431825) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13625449883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1c22844e821) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x2022043c861) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x5702e)) (.fork (leaf 0x16a2cc51833) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2023045c8b1)) (.fork (leaf 0xee19c23827) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1b22e44c889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021e43b869) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3346284d)) (.fork (leaf 0xde19c2782f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023c4768e9)) (.fork (leaf 0x15229c52889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d639c728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x15a29416825)) (.fork (leaf 0x17e2dc53897) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a6ed2a4)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1021842e821) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d639c718a3)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c437851) (leaf 0x123896))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e638c698b3)) (.fork (leaf 0x1762bc568ab) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21a433865) (leaf 0x11a804))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13a26c4a88d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1822c457891) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d439855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622bc5382f) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15226444809) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1568fc)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac31823) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da39462865)) (.fork (leaf 0x16228448889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e635469893)) (.fork (leaf 0x1e61ec39853) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1181c5)) (.fork (leaf 0x1d21a432829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1822844e891) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021fc3785f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x7)) (.fork (leaf 0x1762d4598a3) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x118a2f)) (.fork (leaf 0xee1bc33847) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c54869)) (.fork (leaf 0x1722644a889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x108177) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023e4748d9)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a23346288d)) (.fork (leaf 0xde1ac3382f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x116a2b)) (.fork (leaf 0x19a2744688b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13a2540e815)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1816fb2a8)) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619431823) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1131e3)) (.fork (leaf 0x11518f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x14a19414825) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc29833) (leaf 0x124898))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d62b45588b) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a433829) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be3746d85b)) (.fork (leaf 0x102a03) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e22c456891) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xee1a433827) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be3646b897)) (.fork (leaf 0xf21dc33837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de2bc5588f) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x1da1b43284d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1171a5) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746689d)) (.fork (leaf 0x19623c45883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x19222424809)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 50, 82] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2b3)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xea1a432825) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee39c71867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1e636c69893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12689c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b232463889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15629451883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x14622c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x6a054)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19631461883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1762744d88b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e42c839) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1622bc568a9) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1bc2782f) (leaf 0x122814))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1622a452889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2b44680d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x620bc1682b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(start h 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x152874)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1021842e859) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x15e2444788b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c43786d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f63cc69873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1c632c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f63b47586b)) (.fork (leaf 0x11419b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e22c4578a9) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2bf)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d439855) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1622bc5388f) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b435865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15224444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x640a813024043084)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(start h 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x185703604)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe619c31823) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3b472865)) (.fork (leaf 0x16224446889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b635469893)) (.fork (leaf 0x1e61dc39833) (leaf 0x12581a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x10f1c5)) (.fork (leaf 0x1d21e434865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1c22844e899) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x10813d) (leaf 0x1f23a473869)) (.fork (leaf 0x1b22644b889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc2782f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c5786f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1101df)) (.fork (leaf 0x19a2444688b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x154878)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe61ac32863) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e63ac71863)) (.fork (leaf 0x11018f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a233448851)) (.fork (leaf 0xf61d439853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762b45588b) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21c434867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x17a2744681d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b23544c859)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1822c456891) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x16e2644b893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf21dc39867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17e2bc5588f) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1161ed)) (.fork (leaf 0x1111a5) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13623c45883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1322240c809)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x18c7112ae)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xda1a432845) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a626c49883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2b45288d) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x19231c62889)) (.fork (leaf 0x1d61bc35863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1101a1) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x20220438841) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x6604c)) (.fork (leaf 0x1762dc598a3) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1762744d893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e43b839) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3344684d)) (.fork (leaf 0x1de1bc3382f) (leaf 0xced96242))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722a453889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce394718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xde19c17827)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 62 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x153876)) (leaf 0x1722dc4c839)) (.fork (leaf 0xd619c32863) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e639c718c3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c234466891)) (.fork (leaf 0x1021c436831) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1e634c59873)) (.fork (leaf 0x1d62bc568ab) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1aa324628c3)) (.fork (leaf 0xd219c32829) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc3583b) (leaf 0x12b826))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10f1fb)) (.fork (leaf 0x1622bc48831) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822f45689d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ea1d439865) (leaf 0x12789e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1de2fc588af) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21b43284d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23746689d)) (.fork (leaf 0x1922a444809) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12620c09803)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x188f0a2ac)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca1b432863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea39462865)) (.fork (leaf 0x1a22c448889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe618c29833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1121ab) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ce324638c3)) (.fork (leaf 0x104169) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14227448821) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f636c6985b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x109159) (leaf 0x4e01c)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1722844c889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x10c177) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb215429845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1ac2782f) (leaf 0x121892))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023c4778ed)) (.fork (leaf 0x16e2bc53827) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023846c8d1)) (.fork (leaf 0x15a2744888d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc53837) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15587a)) (leaf 0x1f22e45a839)) (.fork (leaf 0xe619431823) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14224447889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61d439833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa33462845)) (.fork (leaf 0xe21a432829) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021f43d83d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023fc778df)) (.fork (leaf 0x1e22c456831) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd219c23827) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1dc39837) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba334658c5)) (.fork (leaf 0x10a16d) (leaf 0x120810))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19626c45883) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xba1340e80d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x2b7)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd219422825) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x14624c41803) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x79072)) (.fork (leaf 0x1e62dc59893) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c631461883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12a824))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622bc56891) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f63d479873)) (.fork (leaf 0x1d22a452889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d6394718a3)) (.fork (leaf 0x10e18d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a6a059c0b302ad0a261008246850f1c3c55841d383a62eca142c8511769033e06780f702b506c61328267036209ee45a8bbc84db2ec439d8c510e71086610c8bba84d324ec3df86790c75099e5dc8265182e0ce2132c33d1771098e1fc8bb884c3224447e425f8cbe024a12ccbb10bea2b0c39d425785ba0b5c0aa42538caa2eea089c96d022625ca127c1610f621b1435f4245826e11ea121c7910f2e085a11fc1610d8a1c5435f423d82c2082c37586be847722cc4b64239849e3024125423792ea31944b94235839a2eca118c84b10a62f2a117c69f175d08b6210822b8ac214da114c9df13c22f2a10bc97b042d089e4df89b9179508961b4836b02a9088e5de8b451162298c52442198236253410bc97f02b508563518bae842715842b187fc8423037c0708158841f2cdc593853e841b246c48f815682372eec4a4811b129908161a1834902b107fe81c9048834f069c74b41fb834e3a520fcc1a71d2507de0d38e9083eb069c7474181830236a20f9c1811b4d07c60c08da483df06046d141ed830236820c6c18d1b3507ae0c68d9883cf06346cb41e5831a36520f0c18d1b25063e0c78d7c83bf063c6bd41dd831e35e20edc18f1aed07660c78d7483af002c6b641998332348a0eac1991a41073e0cc8d1e838f066468e418b8316340a0c8c19119e506fe0c88cf08327064c67241878326338a0c1ccd50306061c66341bd8306330a0ddcbad0c2506e65d68610836f2eb430741b5975a18320d9cba90bf906c65d582bc827b2eac09e411f974e047a049cbab012506be59386510fc506b6371877483571dec364874083533aa445a8eaa834f3a2c0008e8c834b35fc3688d808347201440388091016056c4878913179506860e48bb2833f09e413f8bb30dda1fe20cecae1176601645dc419b942628540ab419597621d0461b873e831f35c40b08d72831b363c6c881398dde2ecc09c86f1177906266d58dad030b05d45d88711176506066ce81651b3d05fe6af8d5d1a722fbc69d400b8016353c6ad400b833606740cc8d25032e345c0ca8d07032233e40c78181030a06240c6817f0016411c8228c888017002c64b417f82fe32920c6c18d195d06260c48cbc830b06146664181830233720c7c18f19d506766938d36833706640cb818b1a96353469c8d3b1a4e34cc6918d151a0633ec5f58cfc8307060c658815d1965060e0c18cb4833334640b18d1a832f062c0ca8d048317065c0cc818b030e060c66b8cd919a233146638cc1196a022465941998326339a0cbc19119e906560ca8193031e33a20cac19119ed064e66f800319c10646676815f19dd063e0c0818b19b506060c28181199506160c48185197506260c68189195906360c6818f208a410c643418f801632520c6c17f1945062e0c08187199106060c28181197106160c48185195506260c4818b20864104642418b8016324a0c4c17f1941061e0c08183196d06060c28181195106160c28187208240fc6414187801632420c2c17f193d060e0c08ca70306061481e903b18fd06160058c8c830705fc64d41818302060c81f903d1901060e0058c8e830332740bfcbab1931002e5d38c8a8013002461a800a82f30024619800a82d70024618800a82d30024617800a82cf0024613800a800f0024607800a800b00145ed800682cb00145ec800682c700145eb8006800700145ea8006800300045e9800282c300045e8800282bf00045e7800282bb00045e6800282b72eb45d48bc682b32eac5d38bc482af2ea45d68bc282ab2e9c5d58bc082a72e840054151973a002a0a7cb99001505365b6800a82972dac005414996ce002a0a3caf70015051657a800a82832bc4005413f93de002a09dc9ed0015049e463800682432314003411d9186001a08dc8c1000d046645f8006822f22f400341139176001a087c8b9000d043645b80068217221c0014109910a000a083c8810005041643d8002820721d4005410190e6002a07fc86f001503f6382800681f71c0c00340f98e02001a07bc6fd000d03be37d800681db1be400340e98d7a000a06ec673000d03463388006819f19bc00340cd8cd6001a064c669000d031633280068177198c00340b38c6e000a056c62f000d02ae3168006815318ac00340a78c52001a052c627000d028e312800681431884003409f8c3e001a04ec61d000d026e2ef8002812b176c001408d8bb2000a045c5d7000502262e88002810f001c2e78004810b001c2e680048107001c2e580048103001c2e4800480ff001c2e3800480fb001c2e2800480f7000c2e1800080f3000c2e0800080ef000c2df800080eb000c2de800080e7000c2dd800080e3000c2dc800080df16b4004406d8b420022035c573001101a6286800880cf1424004406585860012031c2c100090186147800880bf0a34004405d850e0022026c14f000901260a38004808f05140024045820e0002021c0a50009010604f8004807f01e4000403d80ee000201cc075000100de0368004806b01ac002403180d20012017c067000900ae0328004804f017c0024025804e0002011c025000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x71e0fb81c7070e39d20e3c0071d0506fe0df81f10326361c0f341bf831236ca0dec1bd03de07940ed8d84837b06246d84187838e0d3c1ab81bf030e06f41b1446d8bee00ec5d7446b9ef20f7c7bb440188022ee2199c805176e2024405880702b60b7c1994263919e235413183c086732ecc3bd8338867b05e45b88b9a82672ec43bf833c822305840b6813302210bae5d7867705d509a60af82688417080410541ab83562ec20cfc275033d08b61168bbe88d309245ff824c88cf2ed43f08c410fbd119632781631036265433a40d9977e14fc612853a8127024c06c424f9422093a231c771176511863bb8bb288bf14fc5df445b8a6e2efa22bc541177d11563ee8bb488a71f6c5da44518ee62eca227c775176511063a18bb0887f0004445443794922ef20b5c16b16dd10ce5238bbc8863293c5de442f82f21692216c69b175d10ae34c8bae88471a745d7441b82c619d220cc94f1775104e4a58bba827b04e409e429b80020a6a206c94d1775102e0018630881324145db440792062eda202c16102210ff60b28706817f02fc5d740c181822eba186c30d176d0fd60ae802887db12145de43eb89062ef21f4c4811779072e0e58bb287cf058435f4337866e2ee218ac315176d0c4e1898bb6861f0c3c5db43e58e7e2ec21ecc74117610f5e39d8bb087ab23f45db43cf82f22e6a1dfc901176d0cfe19f8bb8866b0cd45dc43bd962a2efa1ddcb19177d00260048ba487732c445df43b78fb22ed21dacb1b177d0ec658b8bbe875f2c4c5df43ad8a722efa1d5c15f0c75077600485ae839f2ec43878ac30e7d00ee01d8bb70bf62ec20c9c1dd039e359c0bf8d691a9e354c69f8d270325073e6a781ce80573d3c0158f5087532ed43288b270da21f621d3cbaf108a194411743a587c626f41e243a39bc61e0c6f241ad97661dec0d64035806a05621d0cae1073f2ab46338aa486c70d8c66941cf839e355a165c2cb20190e76165900a86af0d5c67f434f869e34321cdcad915590e665dd889d13aa25221cbc8ff176d0e565da88090fb90e467f38fe9072213d45de439397760f741f18bb7113a25421c8cfe715c63fa21c7cefd06963bfa1c6ce35101a38da1c5cbb5100e1b243f043899e9e26047a843879ce209fc73743859c8638d46058e3686230c445db4383976e0c545ef83108703164412841d183a22eca1bfc27f10c22ecc279805903410df6099886117650dee1e38c1b07810c7e5dc82d907f20c7a1bcc97d12f22f2a115c91d1242031e1158bbe8187194432a8baf018e2f7c061437791a617b447e43758e2a1c6c0ab4373971a17fa1b8c209040e05521b7cbb30dda0bd219dc33b17710d9e394872b02ad0d9623f8bbc83af05742f141978e4a1c7c0ab418f976a1f8462487dc831b1b9440387fa8317249c491815683033bf41ad8efe80170d941b38181031a06446c6818f0016349c0c58d2f03ae05fc6a1400b83ae05fc0cb8d471ab2002c6b74367831236da1b2cdc91b71077e0c48db48323077c1b281cf1ab206440cb8d4886cb35ac0e78d4f1aad073e0c88d451a4e064e0c18d2a8323060c0c58d308307073c1b283670322064c1b1818286cf0d5c6804365869e343a1b1cccf00b63342003ce7d000e39fa1b0ceb7000a3ae21afcbb91d8a0bc4763435d9f060ff47c243599fba0bdc7ef42cb859640242a7900685970b2c5df41d5a05205e48154199a06200248194197831634d40cc834f032e344a0c5c1d506b20d5c0c54359869e34421abccfb176a33f412941a997723aac75481a905762ef21aacbb5164a0d4e36787d8869f342432f8d0a869b35746af81cd8d5e1aa40ad41c98bd21a6a024cbb3039201240e6433d8bde1d0a19cc6e30ee50cce44b890485bf27444e58bca8547000416f82a305350cc632587e2865f1f7c5da432d8d9e1f7a195c94717750c9e3eb8bb4864b2a9c62a8aae864714f45df431f977208140ac804f04cd0c764fe89ff02ad0c6e39e8bb086330fe41e243178d422eba0fec1fd02f6165413a8246861712342478158860f243448b815a860b25245dd43019326265c0ad42ff9776056c3208217129d0bde26d8ac5176d0bd63b68bb280b7016c5dc42eb8c8a1a6a171c79b0f2e2f2a170cbb317720ac4277829d066a0724032804902b10b5e46581568597401c8048b29177500ae4c7898902b5009652e8a631795008e0158023004a0b2c06c42d5941628240ab42d386722ee2168cde91bfd0b3e448894e859b225c0ad42cb87f22ee2164c6c517690b1e4a88bba846b2ecc0e98bf704690a9e1538bb0858b3fc40b48ff285873f0c7e28a6914d6056a160c28101b50afe0ad889712a10a9643480d481272fb406a4025854a00ac01180d517da0092017c70f1555009632f82a5005e007400c8025004600440068092855b3c8479b41679f1e059c7c841b1a0260ab2049c1b101250af613c80d4836306c404b8505057d0ac65dc84ef06710a4e149901c855b0a4c80d424f8e121ba412742ab949a2ef208ecbb7023a049c47d410d976e043408788fa8417082c5da8807100103be5d8873d01de1cea153c0f901ee1ce2152c3f917710a863be8774853b2ecc277823485332aac63e8aa8852f1df43c08bca852b3f0c2488fc48527405c0b5901885232d4c37687f6851f1efc3de8156851b1c64556428b8cf2)) (q (ReplayFast.packedGroup 6 0x10221a8c35102b116e65d8877b0d9206ac61d84408b6f1dec0ad45b59f923f2c14a8fb51f7116ce447843e8b633ee47e345af9bc607a46f241bd8746373c0f34183976a114c622845482ff060c0bf81bc8b5b00ec2fa80be8af715ec5da45ab9e0e16a676e8ef08b4f378c3ca8de487d71b240d7c851035d0d965de8365182e0faa291c5f30a4614f22d2cbb10d921e541ec457f9f523ee22bec57f1765156e2ad83e486df2ecc1b786ed0af9168e7068e1486033d3c1808f50819b0374066840c8b432b0c553459f976a1b24425832e8b3b09745d88ac30355166e17782e902a915de5da88070aed165e5de8fb7052a134c7dd8fc90a99137e7bb84df1ef1162674c82af1d35161644e8a328b070ec463e83bc8aff1bb4570836f0afb02842274571900a15c2203cc3b080d13fe40384fe8af71b3c5d8432d976209741968bb48af3094c32880be8aef2ed412e832f0d922ec22bac3e702ad15ce13c80d28ae3202c5e5456f9e6615b67a38f5c8ad73d747b7456984f205cc12342b985720a6a144c2750511159e1eb80a507b1158e55b8ac11795073e0e7855b988a0c6a2aacae106dd154e7d685519f763f222a7c3f90781153626d835d0526125c0df81b103d5082e10085211886082a2a5c80902b5151e17782e906e1150e561870f15c22aa22a0c3c7183a0f0a29fce151c5114f65db85f3158614ee1cb8c61077d14e632383aa8a6f06141f245318d920eda296c8090cb61ff2294c6430755149e2f983970a4702b418d45218dc2201c3ff451981fa03b43ff451797621b2440384668a2b2edc55d889d0a270f540538408857f2eec10c82170c9e0afa288c21702b6225c20c450f9776227459a83048a1b2edc2fa8acd07a9138e27184c08a172ebc4e985f50a132ebc32888510859141e12a826b0499082e370820a8a0b09d40694503966e2eea280c3b7019a0cba27fc6e50ffd13f6421870b107913de2f581d688531c5c38981568627285c5df8429141a2ef2187c30f18260c4a249cbbb0c8e2cd45dd889d092513b6449843e89d7210c38c883c89cf2eec327845501ba1032272ca5714b2056a213c427084a0552270cbbf164627ec1d744df93aa2eea26eca03140a055a083c107021610ca157c2af113e2eda249cbbb137a0c121a5c90d06962eda094cbbd02b20c2c09483e883f33e7c7bd81f8890b3d547b344839e563d12240cf2b1e7d11fe7818f1888fb001c776447b9db23bb21afced91de507d60fa835e88ef38ec72744759c763952238c1e11c4911be7088e24870f384471541d983b237fa1b0cdbf1bb1079e6df8dd2838f071c2498f68838f071c2428f56838f071c2418f40838f071c2408f2c838f06a423f8f1a835306a41c38f048353001c1b08eee800f06a40e381e7000e3a820d4c1a91db5071e20181c708fa399a201c40308f63942201c1ed08ee38f20f6c1e108ea389a0f0c1e108e2384a0f0c1d908de38020ecc18903da37aa0c4c18903c237520c4c1d903123702014c00f001a057402a825700510d6620089e282f3214c0bc89d1159e2ccc5cd42cb93d6186a0ffcaeb0c3107ce5c886168133100c04c41238a0a048a0c1c18303e506f60c18d53037a0d646b241d9830607640ff8d54858b0b141654495892a0b2a24cc2c50931136e24a849889b33efc7e744d79f823f32269cfbf1f9913467d28fb2899b3e947d844cb9ee60d3a263cf4d1ec513167a58f62897f3d347b044b59e963d82259cf211e7112be77c8f0e895b3bec78844a783ee3b920d3ce5b034d129672e81a6894738cc72344a19c62391a24fce331c9112767038e1c8017002c6fb41f39aa607620c1c1f3030634b20f9cd291a810666810819883d7407c0cc41dfa04240920dfd01f204906460c88ddc801706440058de0832706fc6e14191893a077c0f981eb032606446c5449d837e371a24dc1bf1b89066681181988527405414942cba00a0b2a24cd00305950e76800839c892f3ffc1ce42c59fb60b1224acfd905890d8e7eb836286bb3f541b143579fa60d5a1a7cf81069d07ee7bf81fa82cf3df40b3835d1f11059e0b38f9489273d4c242cf3d09073ca4240cf1708ff3c041c3ceeb06c306a476b41f79d4e07da0f8cea503e107be75181ee86bf3a7c0f341a9800e0d7c1b08e9d03523ab21b0c3611d750d7e1af8ec8834f39b40d341e59cd607920edce6903b507d673281c6800f11f40fa80071cc60e1c7394007800e3a0223ece4d08f738e423bce2308eb383c238cdfd08df379c0f6cdd103c306246de41d99ac606f20c4c359031207b40f08d831ac207620c4c1891b5d0d666a881ff9a5234f20c3ccc1030d075665f8186833307fc0cc81d5205d06660cc903683ff07fc1ac81d520590d660cc9034858b0b147f783591fc90b161628ff886c70d8c7f683591fc50d8e1628ff686af0d5c7f583591fc10d5e1628ff4869f0d3c1ae8f8c869f059c7cc41fb83f60d747c541fb82ce3e5a0fcc1f906ba3e1a0fcc1671f2507de0fb81f903523ad20fcc3611d8507de1af8ed083e307c40fb81a91d6507de1b08ec083e30d7c76741ef83de07c40d48eb083e30d8475f41ef86be3b320f3c1e703de06a475741ef86c23af20f3c35f1d95069e0d381e7070e39ea0f3c0071d1107960fd81e5070e39e20f2c0071d0d076e0fc81db070e39da0edc0071d09) (ReplayFast.packedGroup 6 0x378c6f28dcf18063732001cfc300063f1227ac4f5177115d65da8b25076d13de33d84f689bb13742ba46c38152056a122cbbd0ac20912360cbb900b20fe419a46bf8c8a0eaa35ecbcb10162cb422a46bb92da31ac4b746b9955e314c5524695976a2c9c42887b10d291ade1b8841d08091ad67998fc91e8e3eec7ae86910c550f7e1ef8bb68d5b03dc0ad46a397621dec36583d88c332ef43768ae10865145e0ce81a089bf226c20944d1842e056c458897681a3034421544a387b62f2224fc4a3093e38d471b8e2d18163882211c8d9154d032621180c90859133610085f0869f3bf477f838f122a2eda0fcc5171769071e1a781c683df0d3c26641db83b607ba0fbc1911be5071e30c84d0834b18647d7416782ce3d547b6418783f2137c0c381a5038d07c60f884df03ee3b9a342c1f11dc5186e0f88ee082cf059c30d41fb9ee207ea27dc46d0e8513d627a8bbd15c213ec5d944f589ea2ee232ccbb110aa2ed20cbc31d032d01e603c86588c7b01dc31e420b8b12082a273c4e7176915ee48e868489c31664270425d84ba15ec1ec467184ba15ec1eb437786ee2eda32bc07b0ce1000e25580028c0b18145dd463f8f4a18fc32b83aa8a7714ec5db43e78f561b1438983e6861f0c3c5db436189360d82134c6450cba09a2350c08f01ad18c63d286308d3f236446b81568d3b2d441da469b958616fa267c4d5099e2f221d8cb5507611a663d783ae8d2f028c0ad46958d8a0eda349c89d176d0d565da865110a20d52348cf6f03f51a3e0b8805780ae0fd20cbc157032e1b9c3d1868a8b8f2efc48e8b270f4e171a0cdc91d03351a362fa846d06191a2e36383e68d13178c18a45838b062efa1e7cb33079d066e0cd86848d0f111c226862d05ee0f5a342cb27053b1e9c14e441f8ce2055a20ec41d083e055231dcbb50c760eda318c6470c6119d61fc83cc8ce709d41fc80d68ce301dc03987a3047d143644e850c864b0c74192439187221332337c8cf176d19b61c48bba8cd7035c5f280da8cd33d64333c61b1ed6059a332c05905790c5e5d7822f186e0c5a2dbc77f0b6d198e07d815a8cc3357c0758d5c8ad73d1c2b581fa85870a541618bbc8cb30c7444a843e890b12140fc42d791a20b5a32ac6830d020b52329c9c1136d19263fe8c4b0ff5140e2818bb4825f2ef4247812f06c914a63d2865d0a51190633c86430f4a18c231ec20d0a7118ee62c832685e30bc45dc46399c420e347148e3e8bef2ec42fa85f68aa70d7430c855287172ed4428838a8c6f2ecc3bd86e1089d18d656d8ae506f118ce496893102ad18c6498865d07550df61be837e85cf05f400682e7005a18c21c2ce45070a3884714463187ea0552317cbaf138e17d421142bb9c6a182471b427b857609ea316c6d11761000e24884a9177a056453480028c5718647d64135826a0d92314c64d02b5189e341868102ad0b8632f896c853b2d5458e403797660b845dc8bb300a213bc16980370539189602780928c472114328842c8c431ebc5938b1c859f2eec4de82ce8007000c0ad461f916610fa30ecb2516390b8602c82e0817f02fc5da45c3916225c2084c281034102fe3d783548083035402080d28167026c08480b2808702fc02180c089c7130c271459781c603945e4454d97621b3c55e83d685770aec5dc44e18b221382265cbbb164e1712209cbbb0b86104a0eac1d50b2d12560ea854c88d7075424a439188d6132a0fcc39108d607e21abc1d506ad059e23581668937069424d41f589be07d2003c1a509be061c0038ef283df137c0f741f189be07c2253c4df094d064e0d28192832306940c8447d830e069426f847c88e306940c3847083db06940c381ec8353061c0d284df03523c62201c1a5030e100a0ecc1a5030e07620c4c1a5030e06220bfc1a5030e05fa0f0c1a5030e0784715449d8016127226dc1d509b50b160ea82c48933075424c436383aa0d8a1aec1d506b913461c884d0899b0e4426641fb88d607ea1a7c46b1eea0d3a30dc3911f4118661c88fa28c2f19dc33d8156855f0abc5dd46138cee19ec0cd461182da05c40aa460f82b20c2c15484468c1b05ec0be81548bff2ec409985ef0efe17fa304c81d1032056a302c41318c21032301c9291256055a2ffcc47063517f65db802d061d094e1298bb48bf716645c184688bf3196c4b845f790a20f5a2f8c2750499179e0c381a503120b440ec83a31b9d178e1a283471791178610282b5067d177e1c78ef10bbb3b4c76e45db9e0e3c241c78ed308f5175e14984970362175a2eac7f918b21fda2c4c7a91769002e0d28db90baa002a1c8cf9b06263e720d2cbb1034a2ed20eac3911771061e5d8818708da075226fc589177511ae23584df176d17660558bae8baf409c0cc45d583260642288c51117750e5e5db85ed06ee04641cb45d389d21302025c30704cd008e025802307e917460b98175154d173e5a98a07163917366af80e71ab916ee2dd84308aab15545d945cb97621dfc0e7c70f039d08fe0ab82d50dd608fa2e4cb8113f62c722e3cbbf16aa160a2e2cbbb055e194418245c3987e0b1a2e0cbb1159a1b3c136433d957e0cf22dfc39702320f522decbb10e1e16e207bc3b701ee1152298cbb510a214c2090c2b70535043e090810f12e102ae4ec8bba814f02ac053842a8b77045c2194407880e))) (q (q (ReplayFast.packedGroup 6 0x9b414b8a8716b2219c2028008807f2ec41e58bb30e1e12c425b8bb50ca207042c4818f177e1d6c1c585f906da00fc28d83690a52111431680450266055410b854b02ba1064447823f177a13a45dc45f9831612ec25c854f17711016200826a862b0c545dc43cb89de2ee2143ca69086d07060c584bb097207040558319177107065d88bb50bf21b8c5de8657079617a40ae84b7031612e4328875b02ee2d6c3878bbf096212ec25e842d050e0db411281c10e6218b40998259046e2edc20083dd078907065da865109ea18ec190862d03821012143c4b7031612e45d88bb50ca21d6c2fc86e302ee2efc25884bb075a140c1438bb887972ef45ad820d0a52055c16a872a86432ec4387840d043225e44be85ef07e61a9455b8ac10d560f2c5e5827f10ca091a0bbcbb10e1e2ed425b84b109ea06ac1938a830a0605dc226428797621c3c32882870bde0fcc2168ac307820c841c142878ca20a1c10c432797621c3c5da81ab0d922a0c34483268dc72ecc2778bb88bf313a45dc444197621dec364844086572274195456392fe17e21d9c7b90ea50a1e1fc871a82ef2ef43718a6b02ed062e5d8818b10a22ed20c5c919031616245da8651096212dc0c7880b100a2ec425b84b1097612f425c84f50a520ecc5d9870f1772174c5de86570dda2d6c34f8287150e2a5c1f9874a850f2ec438789c1136e27844ef8563079e0a1c11482d50bd20c6a377cb8710c220f21d9c4ef1771062e5d8818b10a22ed20c5c9190ec22ec45da86510eba2ecc38789c10316140c31d811b081a1b24314897912fa15f43af83f283172d6c5d88bb50ca21d6c3ae8bb30e1e062c4e084b7096212ec25c83ad088a18b431d813316662cb41d98a87032a06ac3774761977a13a45dc475f90be219c2b143b3976226dc1d982290d1a11023adc75b17691d762778bb883172ec425b84b1097612f425c84f515322a8c54488d9177213bc2e98bb3177a0fcc376818b177213bc5d988d711b21d720c5cbb50ca2195c0d5869f03161e9431f84550d7e056c3f885ba8ebb24645da8529032d1d6e59a871f8d9e18ea1f9cbb10efe17bc18d40a3814608ba1e8c3f307a20f122d5cee917722edc76a838f0b551a2e38f86e70d151d661b8845a8eaf270421647538cba1afa39ec67f0e790bfe17f815684d702ac4e083c484a309ac128450f8ca2143a2edcee917723b7c77885da89bf137c3144463912a0c121e5c09f0152118a18ac31507951d3e04f842a8e9b19f42f5842c8e9716ec2a547499012201c2884457977e15142ab8456892f125c0d84559977e15142ac845e8e6715142a48bc88e63140c59a84448e5722cc30c41d58e6606940ea41878e62349c39581868bcf1cac69385e6892b1ccc0ea447f8e6612520fbc73108fd001e3958d2703ee001a259c73109650ab639882ac88fb349c395847c88e3349c395847083db349c39581ec8807349c395840283b3349c39581d882ff349c0bf42d18e560b420f0c72b1a4e078224ec72b0939002e395800b1c0e387a149c733052506c639981b08e8f1cc478e47438e5638123a0c72b1c051cfe3988f1e8a1f274c287418f831e115208cc0a7042e056c08c84188e7b0fe41e0473b81ce0fe404940f781ee086236fc3f907811a265de86e301fa05da2ebc4a30d11152e403854a88ab115423385030dbd0ede31683b688eb2e1c33f883c83531cac3988d271dd206a211ac7330932175a018c47503b5009e013803104691ce62f9815a8e67403c5b090108e632eec78989211e290e1671783848e5f04e45b08a4506c9033e1db80cf08a91cb65dd88970e291cae6fc85891bf50d2e77e834b1dfd1c365df870d08b50f261ee83c8862b0c8418a43b58b3216441da42c78c563eea113c227058d11de23b81f488db11b45d8472782da05c4112472187f20f121e4c3f9079106266938d4f0b9a062238ec97118de25ba21fc1570c6610fa38dc36d07811c1e69387068e2f186c77a47159776274c328832a8e23233446981568e1b30a419147098f561eb40ab47079a9e05fa1f8cbbb137a0b1a155caad18d22aaa088c427022105de1558c65086105be0b7817704490f4e1f883d307891c1606f80eb062d128e1e884a28e0718b431d470183b638fc729452b8a6a14ac12446ad8dda294a1cac3950d591bf65dd86510df9076e0fb81da830f07dc0c341f583ee07d20f2c1f703c912960fb84a4834f07dc0d3447d83ee11f20d4c1f703511bfe5de8b530c311bf65dd8b2706091bee07380d68d2b2ed4328869480a7014c1fa46f9843e086c0d04487826e121a37bcbaf13a617d421646f5977e2c9c48e83bc8de701642b9468b93fe1a2a2d1ce43070a0e342d146098c122ed2378cde30f3a3792331c5670cc60f62377c229046d000e7e18fc514d6000a0c0cefd1dfe06041a846eb888230ec1ec46df888a18b63168bb48db7020404285108db32ed432387b5076d18a63148bba84531df43c082288daf00140ad4237842e134432d8236809b013422646298c52086226fcbbb12f6137a36ac77b07c9023e047866a86772ee419f8be506751b4e3d887b502ad1b4677e83071dfd0ff636488070ef60ff2365cbb909e6016419a45cf8f4e173a122cbbd09e60912057c3f900aa0fd405780d483ef398432c8e5e832307dc0c886c71bad06460c88df08d8f) (ReplayFast.packedGroup 6 0x104c31445bb842e1e341bc42e990c21c8c3b9400993c22d64433800882430ba40904413912e104a28cc4310b7614640ad41df93a61bf20ccc1df03311dd64678b8715511dce42284748ee321843d085208edf2cd40374031871a00c2037c64f00dd1db67ac81fa8ed71a1477a456f9e1615ba2c1c5830da1148637088070a411da662188008c07193430147638f42152c23347618316056a3aec7a10a961f8a3a9c0f9042d07ae37685ba837f06fc0f541d59eba3d6434881d48a43200462185208e9b18e40ed474b8f0a1e1c5e545eb975e274c2f586228e8f193c32d841a8e8730ac1d6474182fe079a39fcf0b0dd11cc611280c687030dc41c0466783f6071a0eac66703a91c0e76987028e573d247ae470386be176c774847a8dff26f41f886b7988210622e4c08300fa18a21d9c677076512965aa85c882430da409042ef82b6085c20d40af85de02ba009c01700261ada088c20700260442173c011001e0b9a0f8c4a503e1069e0d381f0894f12942534293834e129a0efc29303bd06fe14981be89671cfc25946ef8e7e3cd2374c73f1e6506460c8874283cb39640f246e39bde1d02147c11b051d046608c8bba817f02fc5dd46db8e9a2eba35ec0870db51ad65dc840100b20b4a03cc07500f118f6038863c8d171e8c345450f8a1e2eea0dcc05b0371047e316811e836f016c0db460b80b62eb430541b580b606d2221c7030885189616a861284e3165c1388bc885670d9c3888aa8839b038431240f1975e10ac36d81cc809f013c07880d485370acc14d46a38422035229cc65d0a710f2616c83dd07923094390436f86de3f0a2eacb5b10c2175234cc8610f4220f234bce3f006111fe2698f0b08fe1cfc35a4695911e1062346c20104ea0e02344c81302b5188e3118bae8c4319e433e81568b872d6c2a582170b8518662c882070a8e08941e043a989a60ea2309c711038a055a301c97f08310b4616883868c030b6418c45f9977a2d6c4598a090c31175637685d48adf1cfc2b786908bb73c243a344958c56125202ec313082201722ebc6810d3d173e39186ee8b670e3471f40dd81ba254a182c8d911ae065a07ac5030609035e32f821101ad03ce07980f4873f0b541cf405d977e2e0c02e45ab8d7a2ed22c1c165030111260d28fba8377016c0dd4443889230a422145519daa2edc5dc8ee9071e0a12051c0a3085914c616c8bb88a3f10b434b822e89f73bc425c44e985ee0a62273ce5703c9131e6f68740897b2aa463a8aa489733c1c3a344b79556315c557436f86de3f12258c4c71eba0e4434883c4873b0b4470b435785a211ba1a7cefd1dfe0d3c4888bca83630d5c1ce81b089533b7c77844a39e0e1d1c797447d8bb61d1a22ac005069908d63158ffd0469076e72981da880b0b4470b8e28846b3eec7e4835d046903d607a8bc888072edc16c85d6879716ac3a341f5880607d21e2c4d30c560ea62a8847e86df12a4255815884e309c406a43558d92210c07783d90bda03e4384846683e707cc30043538d92119a193cb270b9d00a60168028861b1ba41f341f796662cb45e541a988fa06a40fb8291871e3b4a143ca0717062d44310428588f607da0e2c8910c3d05de2f683d6817f2ed432780cd0305022e3d187a502ad01be4bf860480cf226c519405d977e2c9c34c403f807e13a45dc403f807e2ec45da805d0cee19ec0338bb309de2ee2035cbb5166a0d4a033cbbd05aa1e845ad832680bb01742748bb880bb01745d984ef1771017602e891901162efc1b6830c80bb12c425b808b007e2ec45df8285017e1c3c5de8bb50ca213d402e858908aa01145ad86ed050e152c09983f30c5a2a0c22286190a3622cc18686790cfa08fa02ec03f09722ec425e8285176a194405f81770e1e2ef4123827f038a01745ad857d135608da02ec4b9097a091c124805d038a01bc5d8808b177e0a145da8651097612c425b80bf02ee1c3c5de83550a06083c398844d16c218b4033806b04b204cc5db84a305220f121aac4b9097a091c13f8bbd176a194425d8b5b0afa08dc2028218864f1cac11f4287977a22c4143430d897612e41e083f917710a462008236817f2ec45da86510eb5022e01f8bb1096e12c425d84b9176a1a5432888510116184c33d80bf0c060f2c39e8bb88117022c2748bb8811712e45da8bbd123a281c5938bb110a212dc258808b16a21e9c148856881172ec45d9870f007e12e448e8bbd140e2ed459388510ca212dc25884bd09ea2d44193808b048e162414840a9815210aa148c35507520c341de428f976a214429884e702b5022e5de8b511766281c13f82750dfe15541b782371166022c4b4828f05210f2e5da8b2710a22e0c3d783af07520ede28e8444807f00fc4e084bb015612e418c8bb8864309d412343158c5a0f5a0c5c8af0b6500fe5d8803f10a22ed201fc18b0b1200fc48e8bb1096e12c45da835507522c9c222851f0b062d445de84e917710c3628f844483832ec42fa8ac301dd063e5d8870f157a1a8a0c5c03f123a2ec425e84b909ea062c5d98bb50ca22144593818f09d22ee20c7c3270641062e2778bb8807f2ec401f88511769011622684490a060eda01fc4b1096e2ed432881c10b12063c0c58bbf176212ec25c84f507962ecc387803f0156274c4e689d70d1a0c342a6880b062a146c222862d09f6)) (q (ReplayFast.packedGroup 6 0x17865de8561082204ba1dcc5e102b1097655e825c835b2ecc57081ac80432d440108c5b077103be32c80ee8d87212c18d46b78b12091a191cbbf0e860c8a34ec139026e1fda2d7c70f0b5d0f5e5d8842907ad19be0258bb08bcf179c5d8464d8bea212435246458322064c6dc41b388da06ca113c2271775045608a8bb085c70b8c5dc403180622ed21f2c2d907c902fe05f8bb088272eec4e984128a271adc5dd41d983b2144a02bc01100ad0b860ec82e081f303e45d842cd859a2ec2074c0e9176116fe04386cc894b24bc252407b80f616fa1b3c07106cd004e6048782801f003c0094539923e14e2301c603177501be0378bba83bf077c5dd462f8ede2eea174c7a105d1172604285c8838b246c0e24287923a0a1a1ddc4f515d10ebe5df83bb18e20eba212c7690ffd07a613f81e88243109409043b3923e0eca088c00f022106f60de8bb080431a745df401f8042007c18f44959f4e1252312c6ff17750cfe561870f053107ee0fd8f591eb60e24793848084cb08145dc826517ce0cfa30ec65910920932293c3f90a4d0fb65de83ed17f20fa22dfcbb106ea2b0c2df46138f3a0c6a2a6cbb110a215322eccbb10b7f1b142fb44f78b2a13da2dcc3f900b2010227bc2ed0dbd0d9e469836709ed0f562dc8bbc85df0bbc554439997760f5432383990e410cde5dc84f300b20cdc36545b9856a09122d0c7190b4101ae0358bb4826b2ef42b081348b5f27cc2d7445b96c22d5422d40b1977a02c40ac40c1975e00cc07080c085c3144c0ed40db85c2036a2d9c7af0c390cee0ac8205056a0cea113c379044d0cde60c833685df31e455341a385de24240d145af95c20aaa12bc15504ae015e30880568b47385471785a28ae32ed4428871e845f2ebc32889c1045d0f7e4ea83de8a4f055402a8040807b00f41e045138e0e126c6eb84c71c2e07842d98bb48a1b2ec438585b889270fe437943f58cbe25ca018c1ed00610f8e5d7864d07010f565dd892709250f0e1f185d8863f378c6f28bb107462ecc2d7812483d3197c069401d872e056a00dc1e90635006600c801b003a0c7a03cc71100f2055a025c2ed0095084e109879e85df15c448581a285c7037c10882ef056a0cda058c30b056a0fb2025c0b1176a012c1714381975e274c2fa842a85c72efc593891d05c50d6e32286f6821717d418d40e9976e274c2fa80e91122042a074c677109210a430b80e907ad042e08583d4815702ac1e140b181621e845da43518b1a1ec2177c35b06a105be1068624816302c41778baf109219fc0b98719175e270420b84ef0b1e130417b84c90cde05ba026c04d08890bbe02c80b1082e13bc2c6871907f22ed4421866502e6130417b80f90ae6197c20b858d09de1304264871905ee2edc4de8843119e0b3407389bd12320afc35b8c41112e0bba058c41709de163438c8173098213245db850d0b1a05cc02c87b10e420fe41b48665016202d41fa83808a1b2ebc42485f513a607041fc850d06da2ed432880f10cc914361fc83c0870309e41c0406585a6019419a44c3844a1e6a245c2ad09690f961ee82250ce90f6614181dc86830ad41a1834080d7191c035435590861b3c1ec43078c9e1d72166c527176d0b2647083d684e31dfc1f2404b80962e0c5df4259964e0afa025cb87009505be5d78bb70dee17d4317864d01de0c6c2df86c2822b25f408a40bf86aa2ed2025cb83082e0bb43cc84ef0a2605bc2608a970096144c176879915222a5c54f84ef06da2a1c1fc805907922edc1d282590a260f2417687990e420f4c54f8a87017e210c5da4259876209c2025cbaf059a012c5d7884905da1e6454f84ef02de1304543871907f209ac2648bb70bea09641ea88910592185a025cbaf10920bb43cc8a9f09de05bc2608a870e320fe402c826b09922edc37b81c10c9a012a166c2cd09de0bb45de884902de13041b687190cee19ec2648bb704b2184c3628bb4859b13245db850b17690ac65db89d30a1a2eda05fc2ed0e320fe45da816f00b21e8405f827f06fa035411280b100a509c65de8bb716b6158c21986e505620c1c16640bf89de0bb40b784c109860f845db83f9074a0db402c8bb501f2012c4bf864f017e140c3b1852d0cb62024400841b0e5e039c24580d5050609c23b1c5610126117c058820300a608922b1cb5b0ac5012e5db804b059b102429e82cc8a270bb43cc83f907810ec613d86c086ef0ad40ac40f9976a1b241ec80f908cd0bfe364876285c72efc3dd83b0824b078c0ac405180a20b4a08ac979042e17cc171410f880e144c1bb810f05fd004e08a8125002518c634086308ea7119c1ec85670ea516c65de8fb7052a16c235bc2bf042e1ada203c407176d1e4e3c9837885c70b8c18d47b185da153a3d4cb870d3e26da243c561090d06f61b084c7037a1b8a351c0490d45023e06f808e8f3f2ef4096848f06c91e6e1fc83c08f33164c5c18bbe8f2f38fc0f2439f86ce0e7a0ddc1f303751b3603f86cd0eb91e5641c883b154917ae5d7867b0bd51a4e38386928f232e0c0cd4189975e34ec0c4471598d61c523c7cf0b096507567a181d48f1311dc1c68bb48f0f2ed4238838d08ed1a4e1b084c68a331a4c1ea40c58fee1ffc06285188f0b0fe41bd478387f2151c38d4777800a152a31cc18102c61b42314ce150c710bbe3a482ee8827) (q (ReplayFast.packedGroup 6 0x102644e89bd081115c643087f688972ed43288b350ae1111e2258c13088d1866714879682ff05fc26386e30d8e1d02304c3af1bae1b8c2188dbb0e81127624e8bba8a1f2ec46dc83a30d25127644e8b350e2a143a029c49d00a5069e2e185cf093e0e0c0d345fb9e1a1ba22fbcf0d0ddd12ce78684b2895b1a1425645e78d0a3bda2edc61b095917663228e188ba7191470d400b8c8a002a0c8c1911c31173e0c88e1a8b87064400543878bce0e1a237c5e708dd16ce2f38e1686c31c1c1b0449b8e0e126a0bfc17f06c114ee56685b28a53020c29444c98f42173a20dc8070b85053616d814c83b31eac373403183b200c2195c32b17750c9e492832685bb0b6429d423184622eda121cae10485015e16e8056805f1324017429985e20a621b3c65b0835071646681c480f701d41b3407780ee01ea007c16d001d14e63d2853889fb01fc27e45bf8be623dc47a851283c3353c2e681e08b671b3c272889d166a28ca2d6c71915860bba2b5c20f057d14a62db86c90e8913b649a852880a7127c02942e58bda09b20d3c4e7034d014e27681a6805b00b40b882e500a50ebe0bf849a837b36e40c981910e0e06f42b58e1b094e382c2d143839c420e341d742a985520e0a2b5c00b1c36127a25dc2d905da075c5db41ed83da1e2224acfa7097e0e442b58494853313d425d82988b431bac5d843ff813a1d3a06dc0d50802036a130c28307fe09822cfc5a1176d15965dd828717690e6e55b839a83bb15940ee457984ea023a195cb35065515d63ac8bbe8837193c404897f0835153e5da864f0eb503265d785f5019111ee2ed8ee908f514ee1ee86748a6f0ffc295c4f103b904265d9805909e60422265cbbb123a132a15cc2af057109165de82b704890c9e5c083268a330b6c0b9814c87af2ebc33f862280e32ec403a8071159a17b41eb45178cb2210c12644fd810e182227cc65f09250eb61b6891d07590c965db89d306490a467748bb9095a12bc148861a89df0f7416c872085632ee41fc82b088632ecc6e683a3086113b62d184e6888b0c24181844489c32ebc33f83bc81db03ec0768450819b046c06685b689bb0f0c2a0448d8e1213f221fc8b3087d0fb65de82b5091a0fb2256c4ad1dd23bd2261ce0b0b4513061d9816e83cf1c1c0f34479908a194459a85be88eb19ec33b819688cf01641fc80d288ab0fe430c4109976604dc084442f85e2233c2a78bb883b7392c21781da88a7246432944319bae131a0f2c42f03c908f65c3869f05aa08f21fec58f09850fc65a8891d16390ef63ab8bae87730fe41e04325976e17d434d4305860a0c920bcc2db02f10ebe7168e4282172b0c08543998dc20ff21c9cbbd13e62b84218437593820cf632886a4865b2b84356428d957a0a32010c021177d0ac65dc82b70d9506860d08bb2853f212438c8474853b056c2a5865b1005068627981a085371cc45df4051977208142798051077109963888aa684c313e40ee4253875e2efa121c4f50a2d08fe5dc82d904c908f63918ae1154908c64e9826083d72b3436785f683bf0b340ad41d795861bda0bcc4c90ba5053e33085a708aa0c7a0a6c4c909de13020a5cbb10e26176201fc4c9007e13020a4c29f053505165b08b5508bd04fe121879281ff23640eb40fd83d62ef206ec38d08ed02b67da84791f6d01ae3d38b2513f6247403580ad153a0a72056c91d176e2c944fd806b015a2d541de40ad913a2c9436789fb146624745dc84e1015a077c31780fd123a138406e853504c5037648e889d0d9e2c9420889fb146612445aa8b1d119a234c5dc84e101ba1c4426e823f032e1b7409c8bb306ca17ec29286590ace14040ad8bb5177624743a98897057e0fc41ef8541177103f65d78bbd09ca17cc33880ff047a093c07e40ff81ba1c4207ec4691765037648e84e105e22c941cc40ad93f624745c18b550b6501ae5db8b2505622ebc06e83df13a2272c0358bb701ba26f44e589d107be2c9448e82b1175e05e444e86cf13f628cc477814501fa02b45dc81a313f624743678b2501fe1b3c425846681ff2f2c0a48b1d077a2e0c2cc8541065a14ac29b40fd913a1b3c5198145024e04fc07e86cf0c9e114a07ec15b14e2167c16f406b8a7614f40a58b25123a2ebc0bc889d0d9e27ec519814d029e03f401d89fb123a1b3c07f88130202056c08b84ed046201ac1ba423184ba15e42ba414f979629b42a5414b80761b3c196857908a504fe0a28127029a03f434482de81bb2c9448e8bb7056205e444e86cf13f628cc28a8519080e049c09f80fd02b6193c06e413f913a2c9436789fb146624740a58253175e053c118813f072508c619685ac829f2c940a7889d0d9e27ec5198127123a052c327815b14e205145e5889d164a1b3c4fd8a33024e167c0ad417993f62dec5a78b1c829f05e40a7833c829705144a987e3029604fc11845c1976217d42e0473997621ce42ad4743923a2eea38fc54b042e1d1c0ad46ff8c9e106a01bc0371771071650481c48def233c314465584fe09e42be45cf908619542e74057805a015a0e8cbb303a22f9c0e946298e322e1c177442f84022ed4705862884b7096c217402f85ee00bc5d846e78dce21842a58424875f27ec1d746cd966a202c4c88a6f02d5156e5d8870f0b6e156a125c27f10c2092a1d7cb25075d0c8e5df83710645) (ReplayFast.packedGroup 6 0xcf65dd82170139094e5df87af04a50cc62048bb6863f1b5c18f42b39da61c0c1af85f6831b0acc0f4818c840b19842c141e58b9e130c0f241d59e760cf47978f470cce07520ffc6911ffa0f120ddc043040906de319833081ef01c418e80a18c8e02744bd875c813b191c48f8604811b224430b4027804e2eec046834b1761023601386770cfe07fa013c7a1004e02840468bbb13a606ec32881b3108a15841008411013902361598b5b0a5a2ee45dd89d30376056c0d98411042e023432885110e5a248428183b90a8e0eb2050cbbb076602340ff409d845603da046c7a117762ee401381b70ee6023404e84f9014102765dd83b301390d265df8b510de906ce1a48bbd03662eec5d8834b8cee19ec0e2841e86932ee45dd81b313a619445d8850b0c9a016c15ec3f901ce0af2198c63f02ad0b4616881d280073ed45de8689000611fa165c47b1e5d0ace5ad84fe84a72e0c129425995920c6a120c1610b3506ce5dd8bbd03660a1c5df41b383661eb433b8bbb0c7a197c2498bb8836716445de81b303ff2edc5dc82d90f422eec3288027108a016c5ad81ff1166246c2b183c907f209ac1ff82410cbe034c14084ff0d2909065ad89710836085c372880283ff07fc33d841f176107fe32888450f0a0dac1b481ff011211b4377815683ff0b641e483f904d610b20f9c5b31b7100ce5db82d9069200ca0e4c5590bc5053e2a5814e836719045dd809d97721e8401381b70ee60ba414f869f011a072404e81b283932e1c33f88450ca2114c1ba83bd0802039c33241b78f561ca43b940279052009a07bc20f01ed06d647c862280730fe401c859a829f0cc40ad40398072034a0a0cbbb123a0962013c8311056009a050c16f041a1afa01bcbb9097211f41a584e4804f00dc5df8591004d01d655d831d154d009e5dc802707f200dc5df8767108a016c5d885f51586028418d81b505962bb403a807705e2233c46687110782185c321836d03d20eaa03ac07500962eea03ac2ef1552054c03a403797062ee4013876704fe211402d8bb100ee17d438c8ac301420c6c43181b505962bb42b2882f09da0fe40a08041142601d41598173006d0506561871917062ee427683f90e22010455385d1006d009e01385c7177504ee3cf80b0804f164401340f9964a1292055c55d07f60f6203ac141077501a63b585de804f2eec3758bb70ece2ec4013841100ea2ef2013cbb71772009c37580ab00d203e41b583690c2103e616c879a8157009c5de80ab002a0dac30840ab97722ef45d88bb7004e194402d80ab013a1bdc5dc83f904820e2c0f4833708b609ec32240f39dba0cf2034c76704fe016c03483f9036e07cc06a40ab8ca2211416c82dd0e7a1384055842c804f1bac5db87671762009c2088bbd00eb2d6c1d988630ca2016c03481c917721bdc1fc84ef06da09ac0f48073083e182c459823b03fe25c409d89e906b101a648c80751771009e0138bb080a30e740a785b2804f009c1b68bb71772218c32886eb0ece211402d805116b601d427782d907f20df41fc82d909de0a1c328882f0c021bcc332820104d608741ed86f901f2156418b826100d203ca1bec82f013e19940da826b03d207fc18b818d13d21aa4359835909a101465dc827f177a0dfc1be812d05b20fe400a836b00a101d632b83b30ca209fc422805b0cfe270434f87a903760fe406a862913be07a40f98ab70e6e106c03a87e280a3149c02840278dd620c45dc83b30e3219445db876704fe211402d86f70cfe24644e081bb07f2010406a81f30112009c32b82d5083e1a7c3d4839b0316277c03a8394804f2ee413f8bbd06fe13cc3528337004e11cc05846f785b20fe41e046ef82c2095a375c58d0dd50286050809d06351bae0b98bb7029a2ee210ac39d05a1027e04f82148b5727342d544e5869a1e1a0dbc089036d0cf62f384e483e7270433f88450dd60f5a0ddc09f013a0cf20dbc09d037506ce0db81f30365085604e821486e70dcc0d941bb837606ca0e4c2d9177101d6431885b03ed01ce03980750391199e79d83891e863d747ac86668d2b056c10b86948dd7039c1ba45df8e7e177c2fd46e98be6172a373c919057d1b8e2ae85571791096612c8bba864b0e0c70685a2806f2ee4176803683bf2ec419281de8dbb2ec456183f2867b211419e42f580b60bd210ec21d0442034a0a6c41702991b462c8821a817710ac05d86488a1b2ec4421850c8d8f082430646ad9dbe0d7a352c4f300910d06279805907f20d0234dc5cd0ce21e5c7148db90b651a4e7fe85251ff51a263688bb7071e2ee20c0c18117711a1626384b28c132edc0ac82050065167e10f84311b7500ce1ee80328a03373430444e58bf6131e7748ef0839b0fe40e64311977a10541f642c18122016410882c085532edc1a182a885af2edc2f1831085631964421824880472edc16b823102ad005e0be8022802b2ee400b80150b360ac21b0c2f105b2167a10fc361098e1b8c36381e6843709e412341d3976a0e3438040f98436087c0e9406781f214040ad84e500cd00ce019830e8c2717cc30940499766016413c80488ce336e40bf446f9b7211ba329c15903c616822c2cacd0b090bd602c82f48b7725f43a585ba8393185c42481c886ab0d545d84645842e1c720b5c16b1316261c0ad45c190a2170230dc1e706ad))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6442184670cbe019c7d38e0b017e0e1c1d582910e2e0ab4042807d12fe02b2042c3f9074a1af45d88ac30e720212001c01b05e2353c1d785c30ce2173c24f8bb907923b4c2e68db90b660e142538bbb004e0a04233865f00ce023c0e680590e760fe4038859916ee2dfc54983a50e363c947748bb100963f445618719108636e479d82871ffa07141c48f651f4e382c05f8387022a0eac1488717055a12d41c8800305e21c644218411061613cc1d88971148a0f9c3888647013a106428182af11c21a1a001c00300fa02b637f806f0a261f4c164407b91a60bc45d88ac300b20fe414084f515c2019410881650256072c309865303c61b1418d820d11c62384289401b9a9e0ebc2e186710b9e127c5dc83c91da617346dc85b3070a129c5dd8bb100963f445618719004e0a04233865f00ce023c0e6836f00b21cec03882871ffa07142d6837f0b322dfc792807b17722eec5d8804b00e216b42cc8f2516fe0dfc6a783af0ce2173c2e68db90b660e1456187190b86127c013828108ce197c02c873b011e07341e482871ffa07147b2806715c22a2c7748ed3094e2ec40258fd1108636e479d80590502353c1c48fa71c1602fc1c3811507560a4438b82ad096a0e4405684f51762210c20881370616290c5208a3f0396121c1f38971056a247c00d40ad86ce000a03dc4b71dd22ec44218db91e76353c1c48f651f4e382c05f8387022a0eac1488717055a12d41c8807b06260fe451d8a3d12e208ac38d8203007101ee7da800307521bfc232862b10260d3c2b74071804e0a045de84110ac22ee40e6808f0141009e5dd8071050e3ff403d8ed3004e38846a783af0b860e3425087a10b9a019c7d38bb11b72210c38c8ac30cae05fc2e78383094e2ee41fc80590096199407b85731e4a3f442d680df01c2039c065865f05e2234c388836f06ce1754260820d1dd2191c2c18d3b095e07cc15683b90e2e1644042cf6507123c942c1873f097e0e4402c83f917620e9479d85111e8e000c30984b109e61b2c05681ca80e316445d88bbb00e2012c5dc407180e23cec7928bbb1b72019c5de841100f6353c7b28fd117720fe433280df01c2039c1b3858301421a4c71083af0b860e342508ed302fe173c1c184a70712382c70a83b90bb602141be40a1977a13cc09d40859da61cfc774871680e301c41a88bb880e3098c03d8ac30e322eec7e88bb91c42353c1d785c3071a12847698db902fe173c1c184a710860fe42a084dd0cca0b3406f80e701720d9c69d85830d36176c6a7817f0b9a16cc71484dd1da60e341c48e0b05fe11bc0a086971dd23ff4038407b87922ee2013cbb117720fe405080850b322eec7b2807b06d60da4013407b977616640428ac30142315c5dc84dd1086098c1668059038a02fc41d82bd0a721c7c1cb841e804f019c7d38f251c42353c1d785c3071a12847698657004e34ec33885cf0706129c34d85db055a0e2479d84b507222e0c7fe85cd1b7216cc714807a81ef2d6c0c6407b80963f4402c8ed316b61e841c68e211a9e0e247d38e0b05fe11bc34b8edd0bce20c413c86f30c2214b4020865f0006175434e81a0804f009c03d84c081430f245dc40859c42353c1d785c3071a128413c85990142382c0c8838318ae2ef441380f71da6129c4188f3b1e4a2e0c7fe87a117760e247b28067176236e40bf8e150772176c1568bb9092616e4025865f010a3f4424a873f1dd21c5a07bcbbb124200b45d8822515860bfc08885bf062902865de841116fe2e0c5bb85990f422eec1318457106202845dc83f90dbe124c2a082830a8e199432f83e108b6165c3fe8bb102d2068c561853d066502861e48bb8810b2ef42088359069606042a5821280eb18c434f40719e4a0ab438b873f097e3b7427d8edd1e4a3d940ea406787762ec442186cf157a1c6403a89f300e22e1c314842311ae1c245dd8b3500cd01c65dd83bb00ea27cc5dc8bb104a602141298b7f00e20f245db4085851a2b7c03883c9176d01c64f98bb1157a1c6442186cf0ace2cd41aa81c500e214ec2c2870912fe193c0a38a550fc6040416f832a80eb094c2c88bbb17722ef427983bb17621b3c4218253010a2e1c122863106c20fe402c86650ae6032c03a8bb705ba0d041b583690c221a8a042cbbb1772094c093892106d602840424075970e2ec438c8071119e01d2050c25301420f245db40a1966a2ec455e88430d9e1c642b380f6810b2ec44218abd0d9e1c642b38b35010a0d5412983f907922edc038889d0142161407d86630a26045c1d2824100f1049e5d88843157a1b3c38c8567166a02142a084dd07ba2edc038889d01420c745198663024e098c203436197620b641b08bb700e20c721dec97f0c9e18bc195892109b90eee5dd8bb900962ec2183c7650ae102160428306850715741418536848b1c8c5c38bb1157a0d543aa8751055612f44fe89ff11b2175c2464155977a109c1228154877338841c68618875b2ebc4e083d684c3157c13040678ace019a1d5c38d0f2d049630b864c8037055c21485ed0036049418d439b93a20f3a18fc5a70de20c7a07ecae101f9081626385f6806f388423e84b9006e1e1c041820486ff1c645608b7705dd0bfe421807f010e0bfa1bec2ad09290dd60ac87770ff50d7e71b84fd1c690d6603e807f0d110d2e04280870d11) (ReplayFast.packedGroup 6 0x3b740808ef1006e08140558f3b019102ae7b282951e763c942b68f2f0d2202aa087c3f904f204fc087866482d32eec5da8bb7175e05f41d98bb10e3203a656180e902d105f65d98bbb07f21b4413c813f0cca0614087417b976e2ebc5da849c81772ebc3258809017505d62e08bb082db2ebc321828a82d32ec403b8ac304c9057e0f58bb0826304c412140ab9e8612fc33483910155007e6dc8bb11da62edc0d48285003e169c31c413785da04da09fc36906d61844368403d89260fe401e40b5892602d412f410f97622ebc5db89d304c61874087813e82b30cec5dc41559772016419b804106ed054e5db88cd046104fe5db8bb1158607040ef410f8d520f8a072cef101933ed45de8ee917723e9c0c6810f1f863f1425c84ab0191019638b80e4806b1ad403280348277086c39386de823b016c23040c994d618e2027c0c9009e0562086c10d023a10da09bc17b02fa0ff2075ce2101c211da064c0eb0d4102365d788491776180c04680c8825b2ebc33c835a82570a5c12c8bca822b1c4419f41138e1e213c3be807081c337340708bb2821f3e9c79280691e5e04ac7a18391026e1a4402586690cd904063c78685071e1772077cbbf045a0c841b583690c1903963c7873f031903865d88db90746186a065c217082502de24d859e816b09e42dc40038006171c5dd40af87ee162c0ee40ad8c5a1b62010cbbf125e2e0450380208157051c7d4810b02d2064203acfd1027d01762a4825a80372dd400d4057957a16ba01ccfd106b900b61b180278202075200ecf2f00e9000e2c88002803726fc42983ce8007000c5dc8279004e000c00e84cd000605c45d8801b177600b45db801d08d2082420e83710b122d6c32b8ac302e62ee407088cf02ea0bbc0b689bd038a246402c827907f2119c4d48225007203dc32f810f05721aea013c239015e091a00ec01b16b6000c5dc80e1176200b45db8ac302e6233c0ba82ef16fa2dd45dd81c512321964013811500ba007445880e70e3e07e407785ed011500b60018bb904f200b45dc805702da0f92016c239015e091a00ec2790cca19ac20083f4803716440018bb904f203940018bb902e205b45de84f300b209e40898bbb00062ec40558bb71772038446781750cb2009c0658fa707123cec6a783af1b7205fc2e78e4b1c16014c2d184e71da6176c70a817102da00b43a68edd0bce1a1425a8e21158602b40b98fd1137a0e3402c827907f216e415e82250cca0d9c05a80b7063e160c1e6818906ae166c23b815f05661c0c2b681ef1dd20a147988f430eda006c59387a7033615dc00e411388d20dc415b83f900720cd2072c239015e091a065c003176202ac5db8ac3177203844678bbb123226f45de8b350662145406540ad80062ee413c80e5177a10440018bb9176202ac5db8ac302ea05b40b880ad16ea2df45c08bbb12322ee45d8827908ce005411289a90cbe15d41b88b610a2e04544b940e5847202bc12340e184f202b411c80e1048d02be103805904f20fe405782250072199405a867481c302bc22a40cb89e601641fc866505c6059415f40ad82e205b413c845507f2089412683c7016a1992055c591015500b65de841109e60fb42f0802c8157000c5dc805704f202ac5dc8057040e0f92055c24702da0f92050c80706a501d60df8f43030101764bb871d0802078a025cfa7027500b6160815480072ec40018bbb00962ee2001cbb9000609e42dc401b9f4e2ef47db82950331000e5dd85c71762000c00d8bbb0cae01d431482f703ae2edc5dc84bb00660aa40ac8591005a003c1f2401b9772000c5dd8919177a017400d85e107aa07340ac401b80062ee402c8bbd09e62eec48c805d07f202ac332857301c2038c07280e70cbe032c050830b06ce2d842ab801b176e0f7416c84cf05a616441a385e30e66096a00dc7a1177a2ec438c8843123226f456188cf00361dd418380ad13c204544b8827b066e0fa41668139025a0dd2056c11312e602b408a81cb02a61a720c0c76d0301078e32f86f2815b169405641d581f206fa0d2cf4306b2128a0d0c17f1b7104ee7d4813a831b12d42b6839103fd04fe0858fc9031a06fa08acbb1022a1b2409f85a08333051c11a41919f9206640c6c35d01f106062a980f882773e9c09d85b506ba03e40df82c502f313640a382951f6905ae7d4813a815b02b40ad41679eb2059a0b4c1a51f79051e31584d6827718ac7de41379e923d7a095cf470989049e7a38f5e824b170c25041178b86127a005c00b093d042e7fe84da82033ff424c40f99ffa125a06fc3bd1775009e0138bb681ab10fc0ab4047891e111c0238364817f25e42dd4087810e14a2028c17f00a102e63d380f88157161c05540ad8c262ec204ec6a51765023e207817880d72af4035408585fe2ed2039c073175d005e179801680af003402b406980d22ee203dc21f0b6501c60858bb08007000c2e38bba80cf07dc0b540279586148a00dcac310862ddc1cd400380062edc1e48bb880072eec0138071038a2ee402c873b000619444e98bb100ee0492001cd3b0b222eec013807117720734140808f00b20fe406a8bb110861c6400d807b038a012c4698003073e247c323836f0e760f2476982871ffa0fe417883a51e4a3ba46a783af0b8619c42e7849f0b9a36e42d98385094e2ec40258fd11586)) (q (ReplayFast.packedGroup 6 0xa4415684b51dd2042407f8411015201a42b681ef09a6382c3878bb907f2008c16c816d175e09ac5da8851071a19440068bb117661c3c5d7885102122ef41e5847d010e052c075400d9e5e3d0c3b682c71f9200b401385b106ba3ea47e8816701de04342408e21001a0dac070832308ee140c07a855111e6044a00ac109177a01c420882951f4e2eec07f8bb907f2008c16c806502da2ebc1358e4b093636e410f85cf176a2ec4428865107123cec1c78ee91e4a3edc28c8e0b1fa2168c02984e7095e0ab425a80150e1e0e8c05480690ada07bc269810b037e03e41ae8fc9058e1db47a18f2f0796021c0784015977a008c5dc82d907f20164133827909e61b0400a80190212017c10486110092055202fc27900b213cc1418411043604fc234817108ae0c8c386806d0bc611cc02f81ca80e32eec5d7844b176101960118bb905b20fe46dc821f175e2ed45d888511776194407f8f3b02123edc5de87a10e3209ac0b6806502122eec07f8bb907f2008c16c8bb50f422ef400c8bb1175e0ba41d6829f176611b42f7827f09e6016400a86c102aa1a3c072837104f6059404e86450c222d841b5870c80cb3d9430086df06d20dac0ba8fa7052a10440868fd1008a2ecc6e688610746079c1ce80650ac208041078183051e03343f783ff08c1019624d8db9043e173c1c2811717622eec1c4802317720e3c7748f2507721dc40f8829100e20192022c41117720b641fc84f300b21b0413382fd05f20bec3478257008a0dc408884590876117a0bacbb10e322eec3288b3508f215342f7821882db246438d408d84d22e040cd867d0e4a023207ec0fd175d05a65d788451776194459a847902d2137c23a80a282d32eec59a846282a73edc7d58fb91f9616c401640ff8b220422046c5e50c0e03fa03bcbb50ca2275c2d540718e322ebc4288bbb0ca2274c03b80710d7a0234052815a81e317d407886648153382c70a81db1c96382c5da874d05a2031c0f3813f1b99019676a8064814b0294054414f8d56102a0a5cbbb13a61b74028412d97622eec55e8b35022504ae0118baf13a606d208ac7a7100e0faa089cbbb0ca206ac1f98218821f20440d7410d8c1a023a084cbbb0b8e2ed2080c62101f902ae0558bb281fb17a428440cf97621c3c59186510f4e2144367811b031e17fc0a740878bea2b0c04340b39c1607d2011cbb907f22ed45d78bbb0ca2008c2c480fd176208041c58bb710a20e042fa89d301662b0c00980f10d7a19945d981130b961ce438780cf024a1a9c5998b2d16b204aa07ecbbb0b8e2ed2072c3f903d103262fa885115861c3c04340bb80aa07a2011c023176902ae30881088047008c2e38bba80972b8412781148047008c5da8bbb176e2ebc5d885f5108a274c2f582eb015500ae5dd83790201008e025802300562c2457f8bb5176e2ebc5d888510bea1b2456182a7065d012e5dc8baf176e2ed40158bb1158617d4025810f1775012e5d985cb01d100de07e8bbc805700ac5da80b3177500ae01b802b0046164c1448137177100de01b8bb501662eea01bc02b177603245dc402b9c963b4c69c849b1b72087c2e781170526012c6e681e717622ecc1d1839d070a139c2ed8bb5176e2b0c5d785f50b9621442de803702ea00ac79d8bb91fa2008c2c98bbb1e4a19444e980b307020ab47b28d4f01762b8402880e505c20d345ad86ed021901465dd84110ac208ac2b5404b9772043c5dd40379c963b4c69c849b1b72087c2e7811705262ed41c184e70bb62edc5d88ac3175e17d44288ee917723f44011859317763c94059810f055a3d946a78bb31b9a05d41d185bd0b96079c7d3830100a21d3476e80f31de212fc01b83911e5e1cac348804b0cd23cec7a140e59e4a3ba47698bb71dba03cc07241258cb6202432440e99776274c0a0402380462ee2065cb5b0dda218414e40b3975e2ec44288bb70bea271c0b686510db603a2011cbb5176e2ebc5dd89d3004621142f58bb10bea0bac055cbb7176217d403b8ac302a6055a011cbb717762ed45d8859101560a245d785f510a2274c3288077158602cc09b812d0db6008a059cbb1176e2eec5da8baf021e21442c880ab051206145d98ac307e6070403b86510702142c05d85f513a60e8417783130166032c078820f044219ca05dc3f90b2209d45d885f513a62ef42f085610822013c115820f000a0f542e48ac30ab62eca055cbaf176e2eec5da80ab017617ac1d98790817702ac5dd8b55176a1e9c5938bb7176a2ec45d785f510a2274c03b8ac3021e2ecc38785bd0176172c0ef87110679043e2c8810f030a1b42074c0e9176d02ae5db8bbb176a02ac2858bb0820307dc20640ab81562eec5da8bb7175e19f433c80e9976201dc2fa8ac3004502ae5d78bb71776274c5da86510156163417680c9108a19bc5d987230d321cf41b686bd176217d4561831b029602342db40ab8b2202aa064cbb50b1a105c5d78bb713a619445d888510bea15a427b813717660db41238ac30d7a09fc13686c90b96156c06585030f92051429640ab977602ac5da8bb70a162ec2055cbbb176a2edc5d7816901560ecc39180e9176102ae5da8baf02d22eec1c48fd11eca05ec7d38e211a72126c1c681251da62edc7258293176236e428783a30e1e173c1928d4f1dd2139c38b85db021e37340f380510e9a) (ReplayFast.packedGroup 6 0x17bc5d8403d977602a45d78651001a085c20c8bb1083e22cc447856302b500d60078bb3004600f42988034807b008c5dd8591007a24841bd83f9177100f6011801b001e2eec5d786510b222ee416c83f901521b7c1b583690156011400d8bb3175e06cc1b4836b0c2209cc5dd83b3001a2d6c328884505aa2ec420f88b30ac600f40068b5b17762ecc5d78105020e106409c86e503a2046410b879d0bde102c3578664807b187c4478433007a1b9428f404580e62ec201ac00d177213d41398591004606741fc86010dbe0b4c1b5836905fa18440988256801f003c0118591177624843c28bb8801f2ebc00d8bbb076600345ad86ed0f42218414386510e462b842c888450046003c33d803d05aa0bc45dc860101521b7c01a816906d60da430b85f911660414022832d083215f422780fb042d003e5d7801b17760ecc3288591108a008c007804f17720b6405486df02d2188c1b5836908da014c12b8161040e00bc0398bb080a7006c3918baf07660034376886115c21554227808905aa06e425b861502561cd41b9402f801a0b540178156809f028c0548bb8801f2eec3918baf108a1a645bf800d16b61bb43d08861050e1944570859100460bc4549804f00a62ee430080a90dbe003c0b4836b06d201140624053975e21140068ae10e462eec32888610d322dfc5498b7707661bb42aa844f012a2ee40548035074e055c0818105017e1062027c00d0dda2ebc04f80a30ef21e343c58076807b00345d7867b0cee0b543ca400f87f22eec33282f10b2200f436f83690c221a3403080230c020f6c13a85b904c202a41e88201001a0a1c1d3862308da239c3478257083a003c2ac823f009e133c03182d6806b00341868bb0804319f407e401b801a2ebc5dd801b176600845d88919006a19e45ad809b00a62ee2034c6ad0595014e4d584930cbe08ea01ac02117762464006801b176609e45d88015175e21444e0865101fa0c5c051865716b6190416a809b0d3e062c459856302b605943728bb900b2036c38286b10d6600d45be802b15b2297c529403592322ebc4e080230d7226dc16c84f5006901361c480528043006c5d98baf177619440118bb110a22ee40348bbf0b220b6401e86010dbe04ec01083690a5e146c10380b504ae1d6c04b8309088a0c0c091804d023d01a60118bb905b2006c5d98bbb001a281c593891d16a20ed42e386df0a6a04ea010c201027d006e00680690042164400d402f8bf200344598b5b15c22ebc3288023005e187c19682af092201b4221409b801a195c5d789c10c4203f420f401b977601a448c8baf138200340108bb110a22b8405385890402006c32b8b5b0c820494066809a814f2ebc5dd806913822ec400686570c8203340068657175e190434f805713820084428870f15c2194401182ab0d7200bc4da80fd0a12107c06a87370bf20abc036863a8137003432b869f175e270442886510d7226d407e80a30ec2107a034cbbb0b8e008c2c8806906da0dec1fc8bb880d300345ad80231e7616447b28bbb07122ebc5d888510e1e3c94725849b17720e3c054850f013604b47d380690b1208040ed81e5024a069c25680a709163b541c880f30ada1a4401c86691e86128c77485a880d3126c5d88bb90b22008c16c86df0a1e173c08b8baf10a21c3c5dd80a9025a3e9c04d8db9071e0e3479d8f6507120e8c6a78f251c9604fc6e681e7008e139c0f88ee90522122c1c88e0b074634e424d85cf03ce011c2738bbb07122ebc3288f25042a1c04034856d0d2200e43348f43094616a42548ed503da032435e834c814f2eec3288ac301921af439c409b97762c9c5d788510e1e003457086510dfa103408d85c9022616dc5608ab701362dec5848379014e2ebc5dd8651164e046c20682190196043a04dcb27001a281c1f88aa5020a1b4c04d80fc814f17bc1ff80a7029d0336504810105a9032e5d788510d921cdc068815a80db140c036841108ba1132057cf430d2219a401ccfa7007102a60118baf13820f7c2c88600807305ac0bc8065037e03e403d8039052a3ed42bf406d8822083a02fc2c70b52017a024c1c70091017e2518f4300f619a402f857f037e3f1c03640a180be01b40df409d87ee14aa03ace0b0b45012626c80748063126c0d085cf022e012425384e70bb6122c3364007806207b476f8006806b100401a408789e209dc05740399f9600e203dcfc9007101c676f85e680db3f440d840659fa2042a02fcfd108d5014e25984be809301ec1c24047873a0e12016c27f03860472013c7a1019500760238bbc803702845da401983c2353c2e6807a80132df400440159582006a004cae5001100365d78bb1176a2eec0068115164e042448e88510ca203fc5dc8bbd00460fe416c826b099608642f7842b0d5e19945d980cf0e1e02341f981330dbe0bdc208862d076d00365dc8109177a008c208800d06d20adc151400d9f6e2ef403882951f4e2eec1c48f3b1e4a126c6dc821f0b9e2ec400a8bb3074637340f3839d070a045c0328e4b09ce07c414882ad096a3ba408480ff082202a4034856d03de134c7058bb5071a2ee4011800d04020824710810d01c23f4423b810b08fa0072006cfb7177a01c414a8fa717760e2479d8f25093636e410f85cf176200545d983a31b9a079c1ce8385022e019472584e703e2))) (q (q (ReplayFast.packedGroup 6 0x36e40c984310092174c38783a30e8605040748b271dd20f0c26e8d3b00de0dac0f38689008e006427787210f2e3b4c03582990b3607c414887171f4e0184245873f1c420e442b6807309a61a4434b805e801300145dc84ef176d00165dd85c7177a000c5d98bb112320014561804f008a26f410b8c41059e1af405d80091c961e845c381d9014500260018bb317621c3c5dc8009177600540028ac3008a2cb448c804f137a144c0078bb11dfe0d3c475877d0d85003e5de8db9032610c42e980a700b201d4024838d0b8e02ec7108d4f00421e5c0f882951f4e0e2479280171f6e3cec380800f095a01c4245873f0ada07bc2698065037e03e403d82c70eda3d0c2518ee9095100165dd83890b8e3c9400b8fb7177a0e3479d8bb9000637345d88db9032610c42e98bb307463b540de8d4f0b9a1d04023829500363e9c002801b1f4e2eec2e38bbd08220a540018dcd176236e40c984310ba62ecc1d18d4f0e82011c5db83dd17720b6433a85cd1daa06f41c7891907123c9400b8fb7071a3cec3d38b810af62c9c29a85250a3a284c50a80a31dd2392c25784e709161c5c39f856d03de134c0188bb7003a2c9c0198bbd00062ecc387857904ea02ac3078517015a1a7a018ce21080a1c042d484a31e861db4163807b01423f1c2bf8167090215443c38d3b011a27043288218800b00c45db805d177a104416c8bb1010e08042b085e10af202bc13a8081041e182412a80e30a2e1e84002807d01860e52018ce21080a1e5c2ed848b0062392c1748d3b00e61a5c079856d03de134c03281bf01f201ec163876d1e8602cc0344031976236e40c984310ba62ecc1d18047071a10143cb8bbb052a0e247928f3b0e0203cc2b681ef09a601940df80f900f60b1c3b68f4300d211dc705835680372ef414a80031b9a2ec46dc81930862174c5d983a31a9e1d0402385cd1daa2eec1c485c71e4a005c7db8f3b0e1e02e404b808900ee3ba469d8e4b1c4200c417084e70f0e018c03485511e8612043b68167003502065db805d177a021c28380ae80c32ef420a83f9039a15e4188806102520ca410e4017977a2ee45d8800317660bb40588ac3009e02d405b8bbb017e0f4c1fc84f70e360e941b482bf0a26140c6208891112e14443a4871f0102058c0738017024a1f2404587c705c9020621082ed010e08042b080a50ab2117c1b583690a92020205fc00317662ec4561804f1776085c5dc870f008a26f448c80150c4a140c5968c41055e225c288874902421c7c0b1865b07f2039c05d801712e6049411487c90f8e168200bc421028a16241b8801700aa0c2c152872f084902ee1008050816f000c5d98bb101622b0c0278bb905da029c0a083c3063102d62e38bba81632ef45db8bb901620b741b58369013502c62e38bba81532eec4f980df0a75020630680a909c62f2203ec08100fa2edc16c83dd00062ecc154834305ee02c41874095812a07f41f240b18076156a057cbbd0ac2104406c8559176e0b641ee85e30bfa0a6c09a8489086a10e420140ab825e2edc16c803300c2182427a84e9055102a612a8250814f2ec45dd8b270089029610080c68147218431384ea813f162407b40979776246459a8bb10d9e214404b409b8b1e0432021c0c10086056204bcbbb138204cc26f40598d9e2eec56689bd113a0164289408990c21e845c38abd011213aa04ac05505cd01761f784d50b020172047c919170e2ecc43087a109d61a04341870b0afa195c2648027083e1a7c0c54089970e1a0c3408304808b2b0c0278045177501de13a820117762cd448c80031766002400a870f099a145c12e854f0f021df42db889b044e2d2436640739a9e1734238406d97621b2436a402986e21b1c01440639e4a03cc2d48f25177615b409381a50601018609780b0803f36e45d98bb10746392c6e68e210f0e0e34705801e80b301645d8403d849600f202cc5f304e101164de86e680173b4c00582930bb602dc29f8fa7176e2ecc02780e106020aec34b84770089014e5ad8bb100062ecc02980230e71014e0018bb30b3a092c0d6404f8dd22ec201fcbb310be0a8201ec20b049100be06e80688047000c5d988090cb604940cf86b6804314046e68bb3176236e41d187410809003e6e68db90e822ecc5d883a3071a388423b8e0b06ad00362ca8137051100065dd8001176a2efc0068a070f4e0d22000c00f0046163c0008173029a2ee2000cbb317621c3c5da8baf10a22eec5dc80a90046003c16d858f001a0fe40b6812d007a0084320865701361a7c00085f9005e1b1c047403d801e2ebc5d8885117661c3c5dd80a90b1e008c16d83f902da105c0068ae10ca204dc01f82af0b8a10643018b2d12f225ec2db86ed007a113c10b875f035500865d789c10041002e2ec800a8093174c005402b8d22006e2248048801f2ed40068baf001e19045d886571772003400d8719001e2e1c34f82ef156e0dfc5d7867f108a2eec32883ad1382246411784530bd210044f089df047a00ac5d986b10cc9003e00d800d001e2efc1438bba808b03cc245856d0d5a0b2c1c880ae807b0ffc0528450806b0fe405d400f801e2ecc2c8801b175e00340118bbb0ca21e8401a8bb905b20fe405480590e3603dc01e8073176100f65d98bbb01520fe45d7801b0766194401e801b175e211433286af0856) (ReplayFast.packedGroup 5 0x11c006836d123a004c10684dd06a210bc38683970e72009c2a5871f1c16196c72580e7033e139c33582211c42002a006c003176600140048bb117722b0c027800f0e1e2b8432b8bbb038a13bc10b86ed007e2d6c11b800d002a000c5d98bb1000a0024561804f1772003400b8bbb164e0cf402540178e1e2b845dd83f9042e2d6c376801704ea2eec2e3820107f201bc1b3850301ce1bec04980910442015420e845e802f1ce445889710cbe1fd417a8504802b00545d8806f024a1f1c04587c902ed005639c88b1112e25c4289865d13a2272c388816f0a8617b40a883bf003a009448581a300ce0a5a006cbb900062ecc5d8870f000a0024561804f17760fe400785c705da04dc1d28513112e009c0068052801f2eec0e28bb11586013c5ad8657008a246400a89bd165a310411b8511135608a40db85ed003900265dc8bb709de2ec45dc8005176e2eec1c485c71e4a3b540de838f00062ecc1c68f3b1b9a36e40c984310ba60e8c04783271a9e392c3a0804709ce176c245800917622ee40028bb71776171c001808f1766017401983891e763c9476a81bd1c9637346dc81930862174c1d18d4f0e82011c27385db0916173419382d9071e0f74100857900ee025428384cd06de3e9c7058ee9042a074c2d48063094607bc7a1876d0072051c0b38065090206fc2a880f903da01ec69d82c7017a3ed41878411010e0722004ce2100421c04079856d00120b741b4836b16b6000c5d986ed17621c3c4f98057157a1b3c306809b0052008c15880370cc60e4a004cfa703de003c5dd85c700062ecc570870f05ba0da41b580151232023c5ad86ed0c1a026c0148023048e09fc32a844f046e00240ad400f9dd216a42518f430eda00e40b384810aa211dc70583568013088c1144005871a3cec5dc80031b9a2ec46dc8193086201242e98bb307462ef47db801717763c942e38389000a3d940048ac3009e0a5400780751a9e13bc3a08ed3094e00c45de80031b9a2ec46dc81930862174c0078075009200145dc84ef1da6129c14a8bbb17660024561804f1eca0e2479280171f6e0e3479d870f0746057c06f8b351a761a2439c833d0032006c3cb8e210bb601cc245869701e615b401586691e86128c77485a880633e9c01883f9177a10445dd8201014a07342bc805106d60c2c1d281350b3500c671080210f2e176c245839109a601940df80f900f60b1c348856d01e61a5c7058356803b2ec456181ce80371a2c2e38bbd082208042b0822b08be10f409a829b02ba01e44568196801f2ef414a8bbb00062ecc5d880091586013c0028f650712171c79280171f6e0e3479d8bb91b9a)) (q (ReplayFast.packedGroup 4 0x3b402d80e50082034c3248b6106ca04f40a1809904bd0036425885317661b84403870f049a09fc5dd8637084a18d43d187c70f8a0834302400b801e2ee40018bb3000a1b8440387a700162d541008547041614cc29a87fb001a052401a837080230f7416c8042801f171c5dd400b800a000c5d98bb10e1e00242ce850d049a09fc3d386e1100e17c42124009800a05940018bb317621c3c5db8bb905b2002417b82a90c12003c5db8bb905b200140b2800905ee0aa4304800b177e000c5d9820b040e082413f852700220f92007c01315c206b400783388027002c5df8bb7177200145d8800317662ef420882d917760174370877b0e1e004c5df80850101004e3b88013005a0fe413e826f04ce178c2ab854501b1004e0058bbf08222edc02e8bb905b20f74002800317662ec43878517088200ec1878347068a093412a86e301b20274399400f84fe016c1fc804080172edc002800b17720b6400482f7055200363d3880702ca000c5d9852116aa09fc32483f901ad002e5db800502ca2ee400482d905ee0aa42bc860880132edc16c83dd17621b240018bb30ef60594387806d0356065401d865903760c3a002cbb9000637345d88db9032610c42e98bb307463cec002865716b60024561804f17763c942e3800f1eca02a46a784ef0e82) (q (ReplayFast.packedGroup 3 0x2ee400784cd0b7a0fe40038ae1035a0ce413f805b013e145a003cbb900062ec40028009176616f43bd801d0bda0e64286870f0b3a003c26683f9007a201c0b28bbd082212440068589040e082410582330026000c5d8800500122ecc2de877b003a17b4286870f0b3a2ee400784cd00162ef40068bbb1b9a36e40c984310ba60e8c0648d3b03ce011c0248e4b09ce07c41af8e21080a1c0425685cd1a9e1e1c0388e0b000e3c942fd804d07f2151c0b683891f6e01cc03f8083058600ec425885302ca13d431a80111dd23cec769801f0ada00bc241848103f6059c0e3844909a6054c24281871eca3bfc47586248027) (ReplayFast.packedGroup 0 0x5da8001000616442e38bba8007000c5d8800517660024286870f0b3a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80000804000008000004000000000000020085000000810100084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000804000008000004000000000000020085000000810100084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80000804000008000004000000000000020085000000810100084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 44, 52, 59, 84, 86, 91, 101, 158, 183, 206, 215, 235] 0x80000804000008000004000000000000020085000000810100084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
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
