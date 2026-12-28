import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e234466891)) (.fork (leaf 0xee1d439833) (leaf 0x10d613424))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdcdb224a)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2444688b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11d88a)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12d82a)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be35c69897)) (.fork (leaf 0x1021e43a869) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1be35c678c7)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe75c738c)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a224447889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xcdd94242)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x12222408809)) (.fork (leaf 0x16a2a452825) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1025fd3f8)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235462895)) (.fork (leaf 0x1ea1d432855) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de33c5788f)) (.fork (leaf 0x1da2f45682d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3ac6686d)) (.fork (leaf 0x17627c4e89b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe25bd24e)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2444788b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x5a034)) (.fork (leaf 0x14227448821) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xfcdf23e2)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c6a899)) (.fork (leaf 0x18624c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb5d64234)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1be2844f89b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xee5d53a8)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1101e9)) (.fork (leaf 0x16a2744a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd5da4246)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x15a29416825)) (.fork (leaf 0x1d22a453889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x132834)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235469895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x110619268))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xee1cc33863)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1722644a889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xdfdb824c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19a2744680d) (leaf 0x13c848))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xc2d7e23c)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x5)) (.fork (leaf 0x14227c4c821) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x12e8ac)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021fc3785f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb1d5c2b6)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1101f7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xeadce252)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23a4728a9)) (.fork (leaf 0x12e25449883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd1d9c244)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xba1540e815)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1318b2)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3945a8a5)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de33c5786f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xce19431823) (leaf 0x128820)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1131e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2402803004003004)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xffdf825e)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1c23646a859)) (.fork (leaf 0x11e23445883) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb9d6c236)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xf25dd256)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f63bc7586b)) (.fork (leaf 0x16a2744a815) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd95ab248)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762bc568ab) (leaf 0x1538f6))) (.fork (.fork (leaf 0x10a16f) (leaf 0x10a60d418)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ee35c3b857)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1422644b889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12689c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2744888d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc0d7a2f2)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023f47c881)) (.fork (leaf 0x1c22844f89d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xf85e925a)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021f43a86d) (leaf 0x1378be))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1b235c6a8d3)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2744681d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1298a2)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16228448889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x122814)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14f86e))) (.fork (.fork (leaf 0x10216d) (leaf 0x1035ff3fc)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [43, 59, 107, 123] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc39857) (leaf 0x11462126a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17627c4d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe35bf37c)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x19e2bc4888f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc7d8830e)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x73066)) (.fork (leaf 0x1c629451883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xfedf625e)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23646b859)) (.fork (leaf 0x19224444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xb7d68236)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xf05d9256)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16a2744c895) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x124898)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722c454889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x10960b414)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 18 3 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea354698c5)) (.fork (leaf 0xfa1d439855) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622b45288d) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe0dba24c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10f18d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc4581300)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x4e01c)) (.fork (leaf 0x1822844f821) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xfbdf025c)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x12622c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11a804)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023e47b8f5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xecdd2254)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23a472869)) (.fork (leaf 0x1a626c49883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x123896)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x1161a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x106605262)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1dc33837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63ac5d8ab)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe65c5388)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x11018f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xcbd9031e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x11620c05803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x130830)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1b23544c859)) (.fork (leaf 0x15623c45883) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbcd722e2)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf45e1258)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdbdb024a)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xea1942a845)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x10c611266)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1b23542c855)) (.fork (leaf 0x1762bc5588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e27c4b817) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdd5b324a)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2744688b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbfd782ee)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023fc70881)) (.fork (leaf 0x14227c4e891) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xf75e725a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021e43a839) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3ac668cb)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3545a875)) (.fork (leaf 0x13a2544681d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe7dc838e)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xced96242)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x15222414809)) (.fork (leaf 0x16a2b452825) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x102dfe3fa)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 20 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x105175) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da394668ad)) (.fork (leaf 0x1762744d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe2dbe37a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d6394718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc758723e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x6d05a)) (.fork (leaf 0x15629451883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x12f8ae)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23646b859)) (.fork (leaf 0x13224444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xb6d66234)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be2844f897) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x12b826)) (leaf 0x19e32463847)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd65a5348)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xde19c17827)) (.fork (leaf 0x1722a452889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x108e0a264)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba35469895)) (.fork (leaf 0xf21d439855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023e440879)) (.fork (leaf 0x17a2b45588d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1722844c889) (leaf 0x144681286))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe05b924c)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc357f2fc)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7)) (.fork (leaf 0x1c22844f891) (leaf 0x160eba296))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xfb5ef25c)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x138840))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb2d5e2ba)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12a824)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a625449883) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd2d9e33a)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x105e04262)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be3646b857)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13683c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1622bc568ab)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023c4778e9)) (.fork (leaf 0x13a26c4681d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d239471865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1005f925e)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f23646a899)) (.fork (leaf 0x15623445883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbbd702de)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1498e2))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x12c8a8)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13e2644b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12581a)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b45582b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x10ae0e41a)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1348b8))) (.fork (.fork (leaf 0x10ca17) (leaf 0xea1cc32863)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22644b889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xdf5b724c)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11e80c)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c470881)) (.fork (leaf 0x1822844f899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf95eb25a)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021f43a83d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xe9dcc252)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a22c448889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd0d9a244)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xda1341680d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x10716d) (leaf 0x103e003fe)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(bitC h 53 0 3 (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x17e2ec4f89b)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x11419b) (leaf 0x148689288))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe45c124e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x10f1e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x120810)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2102202402803004)) (.fork (leaf 0x1c629c51883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xff5f725e)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19226444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xb8d6a236)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x10ea1b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf15db256)) (leaf 0x1131c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd85a9248)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22e454889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x10716f) (leaf 0x109e0c416)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 18 5 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 3 (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1ea1d439865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3345688d)) (.fork (leaf 0x15a2944682d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13e2744d893) (leaf 0x145683504))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12781e)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x116a2b)) (.fork (leaf 0x11318d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x5602c)) (.fork (leaf 0x1422744c821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xfc5f13e0)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x18622c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb4d62234)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023e47b8d9)) (.fork (leaf 0x14227c4d897) (leaf 0x1478de))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeddd4254)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239454869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd4da2246)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x14227c1081f)) (.fork (leaf 0x1622a453889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x107607262)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11762744c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ba354668c5)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2844e88d) (leaf 0x1458da))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe6dc638a)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x14224447889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x121892)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x14620c11803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x101dfc260)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1101d9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125e44486))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbdd742e6)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xf55e3258)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x142854))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdc5b124a)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec568ab) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1021c434831) (leaf 0x10ce12422)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc31833) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14167b284))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c23746689d)) (.fork (leaf 0x15a2744688b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbf57723a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023fc78881)) (.fork (leaf 0x14227c4e899) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12d8aa)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be35c69857)) (.fork (leaf 0x1021e43a859) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1a233c668cb)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe7dc8250)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14224446889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xce595242)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x102dfe260)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3544a855)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762744d893) (leaf 0x146685286))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe2dbe24e)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2444788b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc6d8623e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x6a054)) (.fork (leaf 0x14e29451883) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x12f82e)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b235c6a859)) (.fork (leaf 0x18628c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb6565234)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4b88f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xeedd63aa)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1aa2744a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xd5da4346)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a452889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x1328b4)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235469855)) (.fork (leaf 0xf21d439865) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x2023c440871)) (.fork (leaf 0x10f1ab) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b22644a889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdfdb836e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2b44680d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc357f23c)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x85)) (.fork (leaf 0x1822844f891) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xfadee25c)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021fc3783f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb255d2b8)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1111f7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd219422825) (leaf 0xeb5cf252)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23a472869)) (.fork (leaf 0x16625449883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd259d338)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2bc53827) (leaf 0x150870))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x105603262)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xee1cc33837) (leaf 0x115623444))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x17e2dc578a7)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x114a27)) (.fork (leaf 0x17a2744d88d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1288a0)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1161e3)) (.fork (leaf 0x19e27c4780f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xca58d240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235464859)) (.fork (leaf 0x13623445883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xba56d236)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1121fb)) (.fork (leaf 0x1be27c4b81f) (leaf 0x149862))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12c828)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd9dac248)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62bc568ab) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x10c16f) (leaf 0x10ae0e264)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(bitC h 48 1 4 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1141d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x134838))) (.fork (.fork (leaf 0x10b13f) (leaf 0x20238440861)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1722644b889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xdedb624c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc157b2f4)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e470881)) (.fork (leaf 0x14227c4e821) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf8dea25a)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ee35c69857)) (.fork (leaf 0x1021f43a85d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3ac728e3)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ba2744681d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xe95cb252)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a228448889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x122894)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x13a2340e80d)) (.fork (leaf 0x10e1a5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x10616d) (leaf 0x103e00260)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc33857) (leaf 0x114621440))) (.fork (.fork (leaf 0xca15424845) (leaf 0x14227c4e89b)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23bc678af)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x147e88288))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe3dc037e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x10d1e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc8589310)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x79072)) (.fork (leaf 0x15629c51883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xfedf63ea)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c4c859)) (.fork (leaf 0x15226444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xb8569236)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x13e26c4781f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xf0dda256)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1aa2744c895) (leaf 0x141852))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd7da8248)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22c454889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x10116f) (leaf 0x109e0c264)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 0 (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1aa34c62895)) (.fork (leaf 0xea1cc32855) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2b45288d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x145683286))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe0dba372)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x11218d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x4f01e)) (.fork (leaf 0x1c22844f821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xfbdf03de)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14622c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb4561234)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14785e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xed5d3254)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239464869)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd45a1246)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1422741081d)) (.fork (leaf 0x15229c52889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee3646b857)) (.fork (leaf 0xee19c2b837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1722dc5a8b3)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422744a81d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe6dc6250)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ca38c52865)) (.fork (leaf 0x12223c46889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x121812)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x19626c45883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbd5732e4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf4de2258)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdbdb035e)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xde19c27847)) (.fork (leaf 0x1762b45588b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1021c436869) (leaf 0x10ce12266)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10e615266))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d62ec578ab) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12681c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44688b) (leaf 0x128649276))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc05792f0)) (leaf 0x16a2cc51833))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844f89d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf7de825a)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ae34c63897)) (.fork (leaf 0x102a03) (leaf 0x13783e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de3ac678cb)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x129822)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1a224446889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xcf597242)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d452825) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x1035ff260)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39867) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17627c4d893) (leaf 0x144858))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe35bf24e)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d639471863)) (.fork (leaf 0x19e27c4888f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xc758730c)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x72064)) (.fork (leaf 0x16629451883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xfe5f525e)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c64859)) (.fork (leaf 0x15224444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0x10914b) (leaf 0x11b806)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1be2844f81f) (leaf 0x148860))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12b8a6)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16a25449815) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x124818)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22a452889) (leaf 0x152874))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x10960b264)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1d439865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023f44087d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b22844c889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe05b9370)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be35c6789f)) (.fork (leaf 0x10e18d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc3d802fe)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x87)) (.fork (leaf 0x14227c48821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xfb5ef3dc)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1ee35c4b857)) (.fork (leaf 0x2022043c841) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1161f7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12a8a4)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a625c49883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x123816)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbe15c0f817)) (.fork (leaf 0x1101a7) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x105e04406)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xee1cc2b837) (leaf 0x1368bc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac578ab)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023c4778d1)) (.fork (leaf 0x17a2744d81d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe65c5250)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ea394718c5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1005f93f0)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1f23646a859)) (.fork (leaf 0x13623c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbc5712e0)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf3de0258)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdb5af24a)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x20230440841)) (.fork (leaf 0x1762b4558a3) (leaf 0x154878))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x133836)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b2354698c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xde1ac33863)) (.fork (leaf 0x1d62ec5588b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422644a889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xdf5b736c)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15a2744680d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11e88c)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x20238460881)) (.fork (leaf 0x1c22844f899) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12e82c)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb155b2b4)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x10d1f7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14685c))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xea5cd252)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e23a4728c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd159b244)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x10a16d) (leaf 0x131832)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 16 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(bitC h 53 0 4 (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39857) (leaf 0x114e22442))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x17a2d4568a5)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3ac678af)) (.fork (leaf 0x11519b) (leaf 0x148689510))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe45c1380)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1111e3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x120890)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x610a212422843084)) (.fork (leaf 0x1c62cc51883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23646a899)) (.fork (leaf 0x1922a444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb956b236)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x10f1fb)) (.fork (leaf 0x13e25c4781f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xf1ddc256)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xd8daa248)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x153876))) (.fork (.fork (leaf 0x108a0f) (leaf 0x10a60d264)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ea1d439855) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2b44682d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e2744d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x12789e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x2023846e8a1)) (.fork (leaf 0x11518d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11f88e)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x5702e)) (.fork (leaf 0x1c22844e891) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfcdf225c)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x14624c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb5563234)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227c4d88f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xee5d5254)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x16a2644a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd55a3246)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xda19416825)) (.fork (leaf 0x1722a453889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x10760740c)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 24 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x106a0b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da394668c5)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744681d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe75c7250)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1da39452865)) (.fork (leaf 0x16224447889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xcd593242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x1025fd260)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1151d9)) (.fork (leaf 0x13a2444688b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11d80a)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023fc7b8df)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14a864))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf5de4258)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdc5b1360)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62b45588b) (leaf 0x15587a))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10d613266)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 15 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13561b984c90ec61f8203ac07509e6268a269c35b06c6022c1c3837089a30e6c2dc85f90b61133e16482c506e113360c0899e89971b44264c7ed0fce0dca263c48b0fda1ed2262c5551331130e19c8433080912fe42e84be89830b7c41584bf90c20dca25ec559133101c60388696886b10cc21a86b4897713cc2778999015e12de06c80db06e1128e4a2840c893f10dc202449d900a201c1b542df9346209c16f882a84fb2694129844284f709ec13e8370892b3864714442f885e31ba23fc42f18d911ee2178c6a88f310bc6344477885e319a1e6c3cd16fd11d61e68b7c88e70f345bd4471879a2de2237c3cd16ed0fd61fa8b7088db0fd45b7446b87ea2db2234c3f516d5119e1fa8b6887ef0fdc5a9446587ee2d42231c3f7169d11861fb8b4c88bf0fdc5a5445d80162d0a208c41115e1116e2088aee88b31044576445788222baa1f8c3f115a10fe61fc8ac088a70fe455f43fb87f62aca1f6c3fb15610f3e55183cf07da2a52228c3cf152111364cb87688897265c2ea444993261722223c997096d11164c9849480ef264403b444385e60b9a220c99f0caa2884329443f8cb216f43154439819e266a217cc6300023192212cb550b8a2d5a211c6bb0d7a1afc36083730ffe20044db441f85fe0ba220cc17d133d00b64cd80cb005a034220acac915960ff627889a087ef2d1c1cd8b4887eb2d945b381158ba6267c08a89a887df2d544f08b5687d72e045c18133826604f44ce85f5133d0f365b983b916e90f2e5998b31160e276c584400b95ea002c2018411165a0f2c5708af11602002c20883f1165a0f2c5978b15162e2c1c5848afd15de105456f43cb963e2c7456b89d915b1002e20c841f08222bcc2018ae507fa2b541fc8ac707ee0f341f583ef07ea0f2c0058e271c4a295a005c00b14c90f2e1e58a7287eb0fd453e43ef87de2a2a1f5c3eb15350f361e68aaa87ef0fdc55c441f95ea2c1220cc41108060fc458c8b1b160e2c2457a8b0115e22b8c20acad11592274c56543cf879e29fc1bc8a80879f0f3c541441195ce0ec4574440387e20ff456943f1880610441f883ed079e2a945538a9f15262a545478a8302fe2a02208c3fb1569100e1fc8ac287fb0ff41fd83f7156d0ff61fc8ac487f72ab40018aae87f32aec1cc8abc87ef0f341f88aa8879b0fac1e68a9887d70fbc1f58a8887df0fd41f78a7a87eb0fd41fb8e251c4629521fbc00b14c50fd61e58a7087e30f341f68a96879b0fac1e68a8687d70fbc1f58a7887df0fbc1f88e231c42294a1f8c00b14c10fbe1e58a6e87db0f341e78a84879b0fac1e68a7687d70fac1f68e211c3e29421f6c00b14bd0fae1e58a6c879f0f3453a83cf07d6387470d8a4c87d7002c52d43cf879629a21e6c3cd079e387c70e8a4e879f002c52e43cd94d60f2e4ca8a668017264452c40098012286400543c98012285c00543c78012285400543c58012284c00543bf8012282c0054007801227dc0054005800a271c00343b9800a271400343b1800a270c0034003800a27040034001800226fc001439b800226f40014399800226ec0014379800226e40014373932e264c4d94371932a26444d8436b9326265c4d74369932226544d643678016262400443658016261c004434592fe002a1a1c97d00150ca64b1800a864f2574005432592b6002a191c95900150c4e49b800a860724d400543018f06001a17cc781000d0bbe3bf800685bf1dec00342dd8ef2001a16bc775000d0ac63b9800685531dc400342a78e9a000a14dc74900050a563a3800285231d0400142898bda001a143c5eb000d09c62f4800684df1794003426b8bc6001a134c5e1000d099e2ef800684cb177400342598bb6001a12bc5ad000509462d58002849716a400142498b4e000a123c5a30005091628c80068487145c00342418a2a001a11dc513000d08a62888006843f143c003421d8a1a001a10dc50b000d085e2848006842b141c003421389b2000a108c4d70005083e26a80028417134c0014209899a001a103c4cb000d080e26480068403131c00341f7898a001a0fac4c3000d07162608006838312fc00341bb897a001a0dcc4bb000d066e23c8002830b11cc001417f88e2000a0b0c00708de00120a6c00708da00120a5c00708d600120a4c00708d200120a3c00708ce00120a2c00708ca001209bc00308c60002091c00308c2000208fc00308be000208ec00308ba000208dc00308b6000208cc00308b2000208bc4530011043622480088217110c00441018882002207fc3fd001103f61fd800881f70fe400440f987ee0022078c3f5001103361948008818f0c9c00440c58496001205fc247000902c612180048143087c0004093843a0002048c21b0001023e1088008811b047c002408b823a0012044c11b0009020e08c800480ff045c002407b81fa0002036c0fb000101a607c800080cb024c002406381220012030c08f0009017e046800480bb0194002405b80c6001202cc0610009015e02f800480770174002402d80b60012015c02d000100a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x115c366841508a60fb43778451151a272c547478388b22c245868af507f51e065838b0d15ea0fea105cd27041634a20a8c15113391dfe4cc870b09de13123bec679097d19865dc866117750346068899a88fb0de43c584af08f91dee4858a4512051bbe3778aa0883b10746f64779883a37aa22cc4591651105620a8acc8d9b1b3456d466d832619b44cf477793461d7444488268eeb268427687728c9b19344cf477393421afc34d43d587c20f544da477193460bfc3ae882e8edf302c3618c0c8ed7268435e85bd0d3d1da64d086bd0d3e096435b47619a4e218c694474d8cd606a43a5c373000a0dc23a4cc4903fe311a3a3cc19181627d4606474599aa1fbc66b474390e226da172c2e513490f7e1ef89a88e8308f41c044b382260dfa02ac0550966266a39ec4ed11121cee26486ad06e51cde17489ff05c917fe42f885b136d17e62fc85ff06d5125e4b6849683ff07fc39d899a8e5f077c0e8470f83be074437fc1b503660da237bc5030ae90b86170886313451176306860f06d5100e1bd89a887ef0de423e43f58c12180c1b543f18f1224643dc43ef93421a7c518869a879b16ec34b42c7933610e44eb80d485870b1c16189b4850333541408cd680170fbc37b83cd07ea0fe45b183f700162bd41f88afd08ba0f2c588400b88ba0f2c2018b151656002c5a246f787d62e321f7cba1173e1bdc5c783ef17211bde1fc8b5f08da11d4232c3eb17150fe623286f708b22cac1fc8403162d1bde5a08459164e2c7458f8b3f16662774598445987f22c4c57a83fb879e2be21fcc3cf07e22bfa1e7c4590dee1bfc1fc83fb0dde0f3a37fc415159d1bde3668adc8ddf1bbc4cd8a9d09662a7a377ca9d00aa2a7a376cc55000e315a375cc91000a324a374cc9f0f1a3282373c6e71336357418f8d5a8dcf356c44d8d5c8dab36fc4908dc0883b26ac6f4841d1bcd116e70483c91c15104670880091c25100e1f88b0308221b342018ae087e3116c36a841507e11b563668ade882b2b244d08acb082a01d44cc46d3990a26a411f8c828da3170c34b46cd95ae021c56c418196622ccc2d0859d06e505f66678ce319ca335466b8cc91406330203fc99f02fa01fc0c046b186e60ec41b840ed933200041c18389069a26d411082e3014e02ac02b80ed06e11ab63ab87b88d53221444089b68d4b107420746958d7e1af426442258002093c11244e789c2139427389991346106c17b822705311a4e25383728d1b24a448a8908844b089411046879216291c48246778d3a268233ac5c30d390e766d1839d1b49120e28f848308f919c644e876e8a3b147428f836a8cdf1e2448c89088723368c1c88da48cbf268413382590d31196e4d0820906e609ac13886988c97267c327864304120dca121c99b043a090c2bb463d8c7a1b4c2854649904a268a323c6951341190e4cf85e504ca193a31ec6d50db2132231dc99f0e6617442f246379a4e34a416588771345189e4828a371219102e20589aa81630ad405882ba8c37228c452836a8c2f189c4ce4613933e0964135864c8c23266c2bc82170beb16141b945578aae266225ac7930f2a0daa02ac4b500aa267a1c3c38707120dc22f6c89b133517ae3fe880306e5085e4cd8579042e15d22f4c8271345179e439887906e51796325899e8bc70e24083835e8bbb07e42e4c12503a5164e4d48233070e15ae1c089e506f50ade11982d5056d157e27185508a8b37bc21e8df0841721ac433837281a71b344db40378f1e1ec201acbbf17a9008e01380230a0900ce27b86b48063287c2bf402581a6266a011c033133a00d40188999006e009c48f8511004600942f98588804b267448f80250b261512012c99b06222692011c025006200cc013803500b200dc01183790b9217744cc899d123e14442af851909e6178c2a289a9030e1cec2b585df06d613f410586b88bc7266c18889a48bc320bc4d145df935610c426d89a30b1f0cb42c745dd933a247c2ee85930a8917764cd83111349164e4cc84f30b2613243c487b28bb7176c4cc4187933e061c4f284cc8abf157c4ce45db8ac615a42a945d99ba60f146ea45d5842a087c2c045d393e207422e4c059004a008c4cf89a9022607cc0c345c78666103a165cd27059634a22d9c0d5133516be1b985ad8eae20ba2d5c7330e6e10e2067c99b13aa033a282c2e51349021e0438505133516a667c8d0e8b4f359c1df8d688b2b37cc2ca45a585ca26922d1c3390809167e19984068a6b14d46fe45958a6a37ea14fc29f1345163e20d840e8a0f0a9c28341b7836e163c4d0459389d226822c7c6bd0d7116264ce862704d618922b5c99d0bf216cc312455f84e209bc31145198a3226722acc89b096214522a2c5451331155628e84dc8813106c204454b85ce26922a2c4f30a22142214fc29d13f20a7a29ec65b0cbe26da29ccda30716369229bc7b114861eba29acdf7078e37e2296c3e71351145628a899a8a33096413286228a2f247c3c485fd120d14562ba8a2b0aed142628489988493092412386b88a2717441b54187830e267a288c7191341143e120826f06e5143617289a48a171fa43f589b68a131544515854e8a0f092c1b544f3934a223417344f18fb6290c3ec44c18982268a1bec37d13fa0dfa26bc99d0e2217f426b44db8f0e13663a887b089af2674246891f0c49) (ReplayFast.packedGroup 6 0x227666d8cf090ff114c662482399623312376ccb119951ba637686e8903b30446124813982230aa401c46f17f520065f38bfa8fff2f9c600446788ce2f52142c285175d1ff65ca8bae8fab0a145d447d3972a2ea23a4c743104635023a1c6eb103a34ba375c6d310263462369c6d310063412369c477100233ca23bc4690e923372234c4530dd6331a229c6d308a611a423b8c788da71b4c65944538dde114c3ff8c3c8ddf1bbc3fe8c268ddf1ac43ea8c128d6311bc3e98bfc88df11bc3a18be888df119c3778bd688cf0fac2378bc087d70a142338baa850b117c1f58b9685070a143fa87f705061ac23a6c66303421d321e4c71b07922214493893f12f520ae44e887e8a5f2274297476d926622c236ac9330ed917664aa89528baf255445745cb92e2254225cc9710bad12564b884b8841b25b42e54079841a01e21e7c3cf105510561e78b23082a1b5459c445f879e117c24a8b24883b176420e4825904a1072461cda11b6123066cf8db0917336846d748b79b3e36ba453cd7d1b1d22866be8d8c913f352c23f489b9a4a34ea448cd231a75222e6928d389107348c69c487d99f2344243bccd119cd21c66698ce690d73344674486999a633a2433c473197910be618842e90cb30cc21748639812307242fcc071839216e6048c1e908f2f745f9482f97be2fd2228c451179920b62288bca80172f2c0058bb490572c8c22f43cf90560f3c57d482b95ee2c3a208ce01082120a66ff841088eb3804702446d9bfe38121fcc3f9176511961fc8bb088a30fe40058bb687f711445cc43f99052119423a846d07f60fe45b0482988a22e72413c4511735104670184108a6b37d429a441d9bc610723bccddf0ef117666de85d8904b36ec2ec46cd9b721b32373cdb70d9911fe6ac847e88f7355c23d45a79aaa169c3738d608b4f169c6b648239a56207668a88139a02200e677880199b21d2666186eb8da632ba239cc8108e511c663f847088d731ec23546e998ee11a2369c4770dd21bac63a86d3190d1bae3758c948dd31ba4651442f988a10ba230cc4308c1115e61f84568ddb30ec22944778ffe11dc3768c390e92312a376c6ed18b11ffe61187fd981e1f565fc87d397ca1d0e5e986ef977a11be5d3846787d62e4a22fcb3708290fae36a83eb08de119c5ac8b3508bd0fae1f58b848dab2c8424acaf716150fb654783ec88b72a341f64411892a104422d8e0e8823104470b4495892a1b5422d8e0c8dab104470a45d98bb2374436a8dc68bb317646ed46cd8d9a373c36a8dc48d9b17646ec447f88fe1b9c6b2447f8b4e35c223dc47b0dce358a23dc5a71add11e623c86e71abd11e62d38d6a88e711cc23c86d3191d11e63758c9c88e71ba4655447188e211cc3698c8c88e71bac64d44718dd232a2235c46b08e21b4c64544718dd63262235c6e9194d11a6234846b0da63222235c6eb192d11a63748ca4885f10bc234874918a511a63768c6088c311fc230874918a111863768c5e88af11ec22b8749189d115e3768c5c88a711e422987491899114e3768c5a88a3114423983fb16ba11aa228c3eb1711105620a847108d211845ad441587d62e1a1f6c4570d9a105422983ed08a21bba247c48f0086266218fc89b063e266a356c6bb0d7e1b0435e83730d521ab2154c4c906e61edc15487de880b26ac21884048c6f349c69486370e851f46098872e8ee30bdc3b847cf934a0c4439b4741934a0bcc17445ed935210c43a0431985d20c642f645c79356106c2e3440f9356106c2074409881226aa241c3790905040e1cd81350222040a2afc9990a46157a3e6c89b0b4915561cc85548ab315644cd41b7835a06da21fc43f1339130e26189aa857b198c0d08b33166216442c5874d01de266206ac2bb13fa0af201dc99b00b600ec06a47cb80be019415c46d9857e275c15c41d183a227ac0ea469f93421a7c512869c82430ee41c4810f0316041c090451b89da0ec436c88750a35103620689aa8f93103c4d540cf819e009204ac3b10129193e327899e8cab19544cf47c1880a26aa3d7c40f13550dde1bb89a88f571a6c4d046998d3226823d3c69f13411cfe003873e8ca319444cf46538ca6267a316c62d13390a6614c89a28e9f00043a74785800a1e12227c3c9089d02ae05589988f2f0ba44d245518aa226622a7c54f1331154e2a989988f2b0ec428d4783905a268a3c0c8291345112e08a844a8443000411046979056268a315c3bf11410a7614e89a285430a844d145ef877217ba035c39900d502be0578998814f029c4cc40a981522662056c0ad133100be1bc802e8307060c4cf4629870226a21bfc37f13510ffe1e283fe82b305644ce415382a62672033c00300cd053e0a7899c82ab05544ce415782ae26722d8c39b0b61086600382188c4b18a44ce46238c4626722bfc62b133915f6312899c8af70f244bd45798d2e2682065c0cb1335101e20389aa8aef15ec4cd44dd873213722bac57f1335124e2ba899a88c715f44cd44558aee266a1c9c579133500260048454848f26740848259048e11221c6c38d072626d222cc99d0be6247c31440438086124c4ce43fb88c6116459d8b3d16662cc41e5878108b22cec1e58b3116662cf42c58b1f16462c3457a83fa8f0326640708b1d16462c3457a83fa88b311643c0878308b22bd41fd8b0f15ee))) (q (q (ReplayFast.packedGroup 6 0xa407fc9a912a626d41eb837f01fe060a12cc9a309da090c3c042579356045448389090686095c4b5896f0972172c225894d04ca09641e38625082e264442ac12512a920ee20b8413132226d2310c3e31369175e4d48431125e0f9c1bb82390dfe00ac0148953138e10622a2c9ab036a26940d988d9134626a4218811513421f641b3823f0bc217a41bb823b09ca0f8c26489b50b9a099412c852d92a604944c9400b8f8e36cc6a88cfd134626ac0d689a10d2a1ae435a89a9086215146c98d130ede2fdc5f08745195a33046ee8d7317a234f46768c2106ce31cc2f085e904761394264861704ca09640f28bbb16ae30d40058465108e2f1c42f8bdb085e2fbc4338c0310ee30642d48c2d08c211c465c8ccd19c633dc6858d1f1122227c29689190cde1ec40bf861a8a5b360445088b713b636ac6cd8d891af611ec6a388d319ea337c6648cb508d6115c6148c1517fe2fac5ec8bc3175a0fec5c78b910c3e18843d843678ea21d743cd890712120d0c12b88a9115a175c2e58973129a0d9c4b54251935210c44c8841305fa0bc418782e3136a254c09c86ff11ea08e41a68402800f269429689ab035a26844d28695000e06b44d0869505ee0c1442a805510b2066c51089a3134206b4504885710761a944b186b90bc21394128898290b30c1417b81ad13421a5402a8a151441215618282f7035a268434a87e710aa268c0d689a11412214c42b883b13521a943ec89630d720f9c2d785e109ca04541bb85cd0ea208e451348558d6a1adc043885509f6140c08a87d906e6266c1dc83111352251421883e7096e08cc1bb40078f2e0c44183830f055e0ab44cd87af0a061ad435c8853022a26a42b5837702020f9c1eb87d9000e04f44a989b5082d001e4d581ad13421a5435a8949128e1ebc3f5840f134628543548007136a105a296c52d10aa286402a87e08a5b26ac0d689a1134a14b44d081ad05ee0c144d18a3110b114b63cb82af055a14b44d581ad1342251c429894913521f8c1f3892906ee045435c86bb146a1aa44d1840e946b26ac518840e8a5b1ad435786bf0d7a04544f5852d06ed216635a86bf0d7a0dcc25f876310b128c64d189a11412214c42b883b0d4a26a43f189630bc216bc1f384e50ea206dc2e6836b022a0de41bb82390dfd289e1b583790dfd288635a8a19810e140c4cd8311142f07e40654a15934606b44d086951412215c41d86a512c61ae42f085af09ca173413282590ea21e6c3ce836b0c4a12b44eb899a94271b044db4a0b9a3e34d2240c1b90901280669a8d46838b05240a281c50c9527fe6c48d4708f635ea4fec05111ed27e60fa81b908a927de4d282fb0a96095412786fe93e303e44da49eb89920dcc3b187e293d30bdc2a546558eb21ed230bc9a10d7a06dc12c86768a2715f40fb857e88b3116451786168903267c0fb84810a261952104c1e503be2674245891f136625d410487510bf2185a4f3c8b71af6276c4f1cd8913c3366c6d542e185c20dc24eecdc907ce372a4edc8250dce14d43bc846d0b2a20a24ecc3831369275e0ef85dc93ab06b44bf8a2912a1274e3b3875311461d3a4e8c6bf06e5272e35f8794932326444d449c783f626d24e2c50d1387097c12d86fe938326943cb8a010a9526fe5f58bfe937b26bc52089b89367122c4d949bb923e1eca4dcc4a9125e1f7a4d9c91f13631ecc51e87b4935f12a449787dc935b139426e49a78d7e1ad24cbc4c906e61d641f849958b7a15e24c9c99d005604cc48f86ff0c4a0004243836a93230e0c1eb837e931706b44d1898b12fe16bc25f8a250f061d5c1b9898f8d7e13ec35a49899336225c4c4498d82720dac00086fe9317252c51486a512a216ba4c4c99b0a0612c424945579446155a4c3c9a505ee1e5a4c2c1cf13d207524c1c75106d5260624083f692ff173c35e86b692fb0a2413486b692f726742de86bd0d3d25e648c89778eba25d63d882010f7116be4d184c1097e13b42d74971891216142ab496d897e0dcc3ab878292c7258c26049659336160c27c857692c7197c0db496193461d744a085e892bf123449287b092bb2664443848d133213bc38c855092b717cc305872f13392566272869892ab26d44a9c1dd03da074a4a8c5cf036d25164cd81f901a110864a28421134508a62bc82290ced1dde4d189410eed0d261a483570f5d06c61018622835f06c40d788d892871adc35a85cf09ee1322470c1ad11c124de11f8853056924d64ce815313be0562364c9a304560b1415040b7810e02dc24946c587be0f6c3ec40f789921b2436240f581ee03d44da493389ee160c2c04927890a0fda491c6050c020daa48ac31105d517ee3ec87dd0562192a2fbc5fb0bee0daa487c48707ed0d064d583411351242e34a84c911f716fc34c4245934613b43d582450d2d123e47b802f133a123c48f87b487fb0ff44cc48f78072049c01748f5847208822c7c58f135501b603680690f810cf619f833d06d123b60a789e702a123ae0c5818f06e123a618882ea91c307cc0ef812503b115ae2b589a891bf149c26e4305860a22244d148d984c2098c1b446c58a161b1426448d78ece1d3a469cd351a6e0b2c68d88d199fa341a467c999015e274405448cb9b063662464cd831b2911e66bb8d5308f1231e6968d3e918b1b4c68e48b19a063472457cd031a2d) (ReplayFast.packedGroup 6 0x1fbc4d287af0d4a03fc4d587af036a06cc4d282f105fa03cc46c82e5061e104c24b40f3800e002c1a18305134a0bf417889ab0d56021c6d980f3068626944d186ab0622266c27b84fd0992065c18782fd05e226ac3d78413027a254c4da82e3060a268412884b902e6074c0f281df12f5065e4d282e3061e36cc17e82f113561ebc0cb83790f861bfa0cbc4c9077226941888b1d05c60c3c1828d5105fa0bc44d586a50f5e37bc4d187e90fce344c4d08ddd1ae634f467689a91b26164c12889dd0a7215bc2b5823f054608e43ec86ff125e24b409c8ba50b6a360407786150bc20c9c43d894d1056255a079c50d056a024c37f80290f3213dc27e84c9016214344d582b501261bfc01483b910762c74077802b12a6009c1bc87af0576042c35289a31a2626846ee8d731a7a26a44ee85390c4a24dc4da87d9132224bc4968ba501e615142da8d8081e726a44ee8d93077203bc6a88def13461fbc68989ab1342377469e8ced163a18542f085e9064e0b6c277894d06e2255c0cb852f00ce14ac07940ff8f2e152c188899b09ee132407f469d8d6e26a421884191346103a20cc0871356268434a87ef134a1ebc210851109ee1a744d282fd05e2045404389a904a2264420986250a1a0ad44da809308311a7626487970a9603fa288c9a513360c4428682b50f32024c02686fe890710c44d443ff936a0ef40c88156838f01d427780a681ff1a6c20984170622266c1878307134226a42c9848313521a6c20984171342015425884ad038e254c07f81d307fe26d2241c511024a04e409e81c7133a1bfc2de84830126215c34c451193521a6c4d0895303a626d44c883ff93ca05741c183ff0ad60ef4049899d12f61bfc2de8511004e1a6403a80a68d3726840f281df0cee16f44ce41c79352104c20b89a1024a04e40e3899d0dfe16f434d80930d321c6442b469b8002268434e869b0b72139c1b548578ad601d4076483b83f212dc06b40f381e60e4a3e1c9a90ade0f1a30ac9a10d2a1e741f6825881df2ccc59880ef01e60dc22dac75d0c3616fc3a785b106d515be209834d070623d44da84198dfe04e44a943c7847215aa1a1c305134a0bf417889ab0d4a1ebc0438d13036a06cc6ee8d3d0f861f1c02a8dcb0ade015418289a505fa0bc44d587af06220c3c171899b09ee13f42b184c91666104c24b8343027a254c25c89b4868726ac3d787c7134a0c444cd84ad04ae104c6c08db309622e9458e82e3061e0c146a882fd05e21a946f789a313421a543f78d131bba33b44d48d930a7209444f283430f8e372c02a8cfd134606b44d086950ede2fdc5f08745195a330457a8d7317a234f461087510ebe1e741b58c7111ea0fb42da86ff16ae19dc34c88f708ca0f3c0f284ef10422e3c22888270ffa1f4c61a8b091a52119c4238bc9178a200442f8bdb17b20f1a1a1c5e10bd20c9c2778343123e24844ce81df024a074c4a9815d083226d22b7c50d01620ad415d88d90126042c6d986ff06f200ac013845b0f3215bc27b84fd0ac612c458e84c9166615143e389a10c2a268c3bb84e504ad18566c0808700aa1e644d4862500aa1f1c2b784f709fa158c2588b1d09922ccc2ef45459342268c1dc8ba508b6254c6a88def0d2a1fbc6b98ced1352364c29c8625136a03fc1eb83830c2a24643ae861b0a8918566c082590bc20b6c1b88197030e0ffc0e18921077a24d43d8861512f51e6650b899a8c4b07ec310c3e30011177e1dc8ba5135214e46c989ab134a254c6d98dcb060a354417e82f11bde268c4d086950fde344c6ee8d731a7a33b44da80ff07ae0e0c12c85e10bd20c9c16d84ef06860dc449085cb832e0ffa12cccfd134626840d6876f17ee2f843a28cad19822bd45e88c210ea21d7c1b58c710b6a2d5c33b869908ca0f3c0f284ef104211444138c3503a62c246948847175a05743ea885f17922ee45e28035085e2f6c5ec880104b1151609e87b10e9e010c2fc899d03be064449a44b9827a26ac4d483830ad608e437f88f7005e2674021891f0bbe17e224bc13b12a6112e4da83d3075e0eb220cc38307fd0d0e4d0890706861ec4021894d129e172c24b896f088a25ac2de871b0ced0f1e217825997de2fac4338c0317fe21dc60c8c170b5230b4614888308c2115c44f847108d6228465c8cb5116e05f466489db19ee337c6d58d0b19ea366c68f88d313fd095e30d866e801726ac00389a5135210c43d786a504ae26ac0d689a10d2a1ad435c89a908621a943d78115000e06d40d989a505ee0bc417e83050a72104c4c882510a1a236412c89ab035a268434a86b91352277408a80550c822e94005813d12a626d40fd83e3083109662eb87d90a8a08fc09e837712a6188212bc7970a960c44183830f04ae26ac4d48431081d095e4d581b5134a06cc46c81ad13421a5435c86b5135210c408a8259134626ac0d689a10d2a1ae435a89a9086204543e38641078e1e7c3d0888504ae04f44a9883a878f26ac0d689a10d2a1ae43208ba5135227742188115078e04f44a9883a878f1f1c4d189ab035a268434a86b90d6a26a4218800b06ce36942f085e904d208ec264425988aa14541e3879904b2132430b865f03ca01d420b8413132203d405543c7935626a42188115082e104c4c885d7136a151409e8952830726a4218892f07ce0ddc11c86ff0056)) (q (ReplayFast.packedGroup 6 0xc9c222894d0bb2126a03bc7970a960c7c188830f11b2266c25887dd0fb226a4264823f076213b43ba84f703ca1ae422a8515022a16442018377015603e41f4829700f201da10ec9a3081d06de18f83110fba12c44cd41978d7e0dcc360869505ee0c140b980ff068a1f8a03cc07907e5060e043813d05760dcc43985ac82eb03fc1b984ed0d2e21e415f823f135103fe3ab82d70bc1015e18f8311133612c43ee84c909da090c34b400b933e26ac4d083b90d7a27544a884830d4a021c34d800b134a266c188850d01620ad425b8093004a00a437f400b933e24bc2e7895109fa12c42f2864d0c160fd42f986630002267449a80390dfd001e4d58007086226a2003c007063e03fc4d589a10f5e1084003831f130e268c0d68ddd19da1af4209818313561ebc00389a10842104c6ee8ced109e015c00387bf0f8a213c4d587af063e261c4d28797036a06cc28688d91342108420986bd0d360ee417e82f1134626a42c98625073a1a64272800b036e021c15a82bb01261bfc1bc802b004e00a40ba883b163905d64d589a10d7a1a6c4d281d305fa0bc44d4862512a626d44c8817508b6268c1ce869909ca0ee42c980ef1b96344c6d983051bba34f42a285b51b02177a0c1c6b50d6e214420c805681ff060c18f8797130e26843d78421068a26ac18289a10b5e268c0d689a90b2603cc12c80ff0d7e03b20c1c9ab130e1e5c18289a10f5e10842d789a3035a26a42c981830d6a1adc04384190a2213dc07f413d827a268a0c1c5af0d7e1a5407f417393461afc35d83730e761d5c48e89130bc221b44db416d93461a5426486b9027b13b410e869681db13b4076877481e7268c4d08695099213b43ba877701db1a6434b8a2f064e08744a686b9129e083412340579a26268435e869b077206d44d281b3063e143446c8db30f2e0c1417e82f1130e268c69e89a90b261894077839d0d32139400581b7010e144415a857301262c7437f83790056009c4a981971369002e08a85cd04ca264429689b4800f26ac00384311351001e02b800b000e26ac0d689a1134a1ebc21080ed135626843d7842100ae002c00381ad134a0bdc18280f30826269417e82f1035a268435e86b50d6e021c08a89a904a2189428682b5030604f2079c0f305c605b44d080870a2202c427b80ff135105b635a86bf06e6001407f89a881e7269417b89a308260bf417881ad13420b94188830f133609440798173022a13dc35b816d06e503b63cb854b06220c1c187899b081e105c20989a3070213dc1c183731352164c3ab80ed022a043c1bd86b6870706b44d083b90d7a1a6c35b865f0b260d0a12cc75d07e1015e4d58483081e26ac24186a50f5e002c00389a1134a268c02b89a31356120c352800b000e26841828259060a268c4d584830d4a1ebc0058007134237744d28ced0706021c35384f709fa0f1418289a505fa0bc424186a51a2606d40d98d3d07721a6c20983ff05c6236405882b51b6603bc04986ff06f200ac013802912a6074c41d81fb163a065c4da43ff89061a9434d89a502e60b921e2c3730e7626a4002891f01fe267417181df02e50e0e18289a505fa0bc44d189ab035a120c35287af0016001c4d084130706104c4d282fd05e226840db85cd0cbe04544d482511322139428686250bae26d43ee8953095a26321c1c9a90b2603cc171862501fe1afc27686b90d2e045443c8183027a0afa12cc99b0a22275c043899d123e1ee43d987570ea2121c1c189a1036e173412c438386e61cf435f8775145e1a6202bc7970a960c44183830f13360e0404386a709ee0e0c4d184830d4a26841dc869b082e104c1ce86770d32151c03a81c70156009c02b86ff01261f2c2c9837087070dcc4d4875701da105c209810f07fe13dc1b98757000a26a4353834303ca077c0ee8677133a26d448f83c507061cec3da856b103e18643b287e30fc21e144968563064a1cfc35443ff8f561a643c081e5145e21cc4ce82b9024a024c0e986ff02ba0ffa24bc5c313390ffe013893486870d0c4d0439d8b8216f44ce812512a60ffa1c0c30f060e268c0d689a1073a105c2098381035a26844d185930826105c4d4830f060e1d5c0768115021e0dec35c438186e61afc27687750d721a6408a8a2f132221544ce437b8d761b040b6837b068701d427781c70156009c02b834286f7268c3ab82df0f02221444082d70fc624a449689b682db26a40ef81dd133a26d448f8383092e15ac3b287e281db164c209841713520c3c18389a3134226440c189b50fc607744a9823f05ae04e40b687810dfe01d427780ec82db26a41bd816d0701125e494892d0d59123e0ef899d03ca19d44d0439d93420ee430b86bd036e197c34d854700ea071c055802700ae164c1a1c6ff06e2024c3e542598cbe13941b54197873a116c34d81d31aa2268c6f78d731352364c4c889dd02ea05745d28935123e1ee43ae8d8104b105ce187830505fa0bc412887c30dfe04e40e9817311ee00bc4ce8043137504f611f87e281ff268c1b9873b05be1d5c48f807509de1edc2f0899d008621cc0ef8125126a02bc06a805f11d503ce4d282e5061e0bf417881ad134226a412887c30ade045437f856b0d7204e411f86bf0fc20dcc02a8757091d002e00389ab035a268434a800b0d3a26ac241840f1346002c4d589a10d2a) (ReplayFast.packedGroup 6 0x1e24484482d934a094c17d82e688a3109441689551746197c4a2845092ab1194228465f87e22e3a22dcd73068235d2212cb5516ae116c21289a088b704244ce43ed9352372c4ee865e82db0fb420c89990922116a07fc0ff02da268a09ecd511a9e04f44a7c88d133125367038410928b0fec1fc48fb92da268a47bc1f9032d23764d483770806045c07c404f825e013a46dc661172122b64d4823d07b60dda215c99f0b9e198c32941e583ca10ac2bc487b934613b443c86488427084c108849290b326ac218858e87cf237446d837283330f9c1ee8906809718d40cc804b030d215e18382ea8d9308fc11e87ed137101ce03986c906e121563ef86430991214604385030571213e59980e1166120ee11e830d057d11662f98458809f013c3e5482b92961eba3e5c039005d1f164f489a4830b06140bf84928f8715dc0dd84928aa726642c284890eb2288c2a947bf89ee269a3b2c7fb12261ee23acc97113311cfe31c8a230ca91b3e4cd8373094e1842365c99f125e12c41fa85fa8d57266c2c184f70aed008e0118047005d1a9e1ee83ac8d3b1edc3dc84911242054234dc4fd0aa919d6186892f036d197e497899e8cab268435e88fa8c73268435e85bf0ced186649087b28bb71c5c38f850a8ad324bc25887d88ac71ecc16e87b08aaf26642b185690aae176a30bc99d0be610fa30ac7210e32074c092899c84df15e413787aa8bcf268438c89948bbf08dc11045d99336129c2e045d7807a00ba100c2070402153a2e0c99b0a0614522dac1df0262074a2d6c30d05c915be264865506e511064cf86590b9e110202bc4c900ad03ce67a8d0d1a3e03ca2a3c4c906e61d643dc400b80161ee22a2c3df0fb909fe13f8370887f267432c85bd087e287431643af875e26d210dc21b04821152152c65906e5087e15282a30ad5085610f821508a914be6cb8da68a5b2ee40cc8bba8a5726a4087838906f9144660586cb1819133e0b189348973268435f84ed0829126e4d087150d761a7a24bcd071a3634c220ac9a10d3228bc3d5403389921a5401943cf89fa1aba1e5c3cf07961052241c0770dfd10ee021848d014d10ae0ef84971341106622d804307d90ffe65a8cc887e72ee43398bba8593267409283c680e7268c03982c9053d0fc65dc819317750fa669382db1a510f1e4ce837111d600fc49a43c593d60e763f689bc858310ec11e82b5140e0b021c2c9a9080627ec1bf43839b0a365a1c0cbb90cd62eea1bdcbe317d509c64cf85cf0ca609c435c4367933e173c35b82710ca50d163f689b286870c4401280b1096d0c9e60586cf18190b8e69385e71a51099e35a82670d5d0a5e4cf85cf0d7209c432642518bc208ec2f4424787ce267a10ec9a908560e14201420983ca077c4ce891f087d07ee12f825b06d107de0f781d283c71f7452087de83bb129c3ee419783be04940e9418393421af434d41759772198c5dd41739352364c29c88b71b3636ac4ed416d98e208bc639413d9a9e0c146a840ff98e21d7c63940f9870a2762076c75d119901e60f181dd1369001e4d580f913562694003830d1389001e4d58007086226a2003c079000e051c4d58145099206b400180ed135626843d7842100f2001c0a389f7028a13240d68003134a03fc0a389f7028a13244d282f705e20bf44d189b3133a104c0ef812512a6074c0fd89b503220ef449a815700720d3c03b86fe81ff1e5c2a5831f0622266c25387dd0fc224a449689a9047e0f9c2b58377022a043c35b86af0d761b04043850309fa0ae426780c513460dc435482db04120d0c34b40ed933e26bc4de89b9063e03b207cc7c1086226a2079c89b11a6227c6a388a108f6279a076c9a9047e0ad415f808700c21abc1c38115080502ce35d8a1280f3001c4d589f7134a120c3d780ed135606b40a381450992268417b82f105fa0c144d189b300f2267c25489af137a26e4497831f068a26ac2418003029226a411f8937057e021c03083870806045432686b903ee1b043db894d0ea202ca076c797063e0c44183830f01da051c0a284c9135e267c4cd84a709061f844d4823f0ad604044d9899d024a254c20b89d881db268c20740b392ae19c42264079933a077c2098483024a254c0e981fb136a06441de893502ae00e41a786ff00ef0f1c4d4400793562694003830d0a1a270c3e084311351001e4d5800713ee1f0421889a8800f26ac00387c1086226a202bc3730e761d5c005ca1d0f6d001e4d58007086226a2003c007133e24bc4d589a1035a269403b80ed130e1e5c4d18077135626843d78421000e267c497800b035a269417b830500ae262c286807903061ad435786bf0d8205cc2e883730e761d5c07f82df123e17843db87e30fbe01d427284ef133a21cc021817f11320dac0ef82bb015e266c00080b30dfe00ac0e940ed862206dc4cd8695128501e634a84c9027a1ad203bc9a10f5e1084003899f125e002c4d280770d2a06dc4c38797032e268a03bc21d135626843d78421000e267c497800b035a06d40d989a500ee26ac4d087af0842001c4cf892f001606b40da81b3134a0bdc182898b00ae143446c8079134a26843d7842100ae13240b684ed0bd21a5c4d480f306ce21e41a28639057e08fc3ec407982ea1f8c3ef8345095e09644d080ed06e61cec3ab82df123e1edc2f084ef0086)))) (q (q (ReplayFast.packedGroup 6 0x1f0a118c231044129ce4ce8709113d08de11f82370fb10646293852906d506360c8818d1369138e27184dc94c726dc360893b0f55296618f850c93eb34d452e8a2093ab2e443fe899d17862f141f88ba30fa5174e0ef85d303a5274e4d2831503f614124c9c26f06e526464cf83f50bc9263639685210aed07ce0ff81f30d69218e6988d330ec2344c45745c19336225c2e0485b90c6216c6058c0d180627d45fb490b963a2bd41e5405986be055c0a88059070d229e48589a088ff11fc453446b88fe264a22bc45708d511962328bc693170fe45e448a79316229a498c98b1b151d262d38d2d1a8911ce23c80ff02da10943a4447188e203fc2398cbe8e4311c465d471d88e232e22d3c5a7131919a66a489908ccb0b2c4d182e30cd2199431b42479262091a0f5c71d13421c840f589988e3b267438e89a08e9f186c52c412382461d3a3c0c5210f01256e34089d4848b09144d04937910e298a308c1470c211cfe39f89a08c2b1c2c30a41b7861a06da46fc78f13a51c96303895a8b0f1484392858707251f2e21e89368d2f1a1427288de896726a421984b282831e440a04397809a1f2a1c8cda31b4a0e441cb432f8d2e268a112c32f04720892538c68102661bcc0e747fd904e1ff2537c1ff0e5a074a536c91f0ac529ae3ae89190f6129a60da89aa94cf08841b44a6389de298a532c4890f6d298e3ae8941106129862dc857894bf0ce44d44a5d9a8e264252dc4b10bc929661b583f50ba219f44e74a57934209644a0890a94ab247c24687b094a7267c39585fa94a307fc0fc899f125e0fd425785fa939f16ec2d84141895605022aac4e30aa915ee49f857a866f273c4d44335866a0cdc1b446479342191c2bc41e593421c742e1864703c9273e4a587c9065a26aa4afc75d12bd00964cd80d1139e0092313c61b0c4d27164e289928f97049c3e54a4f87d6269c01a83f117452936698865d931a350c2d342a58cba0a923becbb917760fcc3be4a458d161a241b540e5850e0dca00fc01f003a2ccc59880ef01ca26644b8899a9487347c500ca01132128f629c89a88e9f186c3aa874e940733545018cd6918f231c23c4a3b89621f724e6c99d02b227340ab4a378d6a28d651986b2884310844d0412d825a04bc1b440ab81562662323ca3b0c8d28c65fb876f17fe30524b6c99d091a25b2233c9991612119a4f1c6e71316278a3b5c9a10e321daa1d9c9a10d7a10521c6c0dd01be0e3425b43af87660eba3a3cc1b0e8e2fdc5ff433b867623d2517c02f06d10c9e288832706e50e5e1cb89b48b8b302c36b8c0c834f26740ef81528347068c0d389b4821304242e2899c944f02040354a239a6a36ac6a38d9b132228864c58d88943326a41ee8376942f26a41ee837e942b1c242bc4a13847e1b621fec70b09de154203ac07507f9282600182d506e1281e088837693ff17c42bf49fb933a04240aa40b18872017c065402d93b600b4058837093cf1d1466f49758f7225d44f349e98eba24643dc897913cf0bbc1b949db9336036403e80d080c7029c03180a8893f26ac0d6849e83432ee45dd81a103520dc22fac5830be902260a8808902a525be08a84029257037406f89b4914303141b8489f933a170c48d857c8b3f26ac20d859e8fab00f423dc12f02a1119e1e58995109e2c7222fc3b906e5116e4e58372883324ac3f581e287db0fb46ce88c312de276a1fdc42513322bd45d183fb175a267c20c8b0917862f145dc8bbb0fa60af422f4173884a2e8c4cc841916121f544cf803511b6119a09ec3ed027a116c66788690b52220c44f88a102e636246bd847b1a8e34d468f8d0b02fa33da079c3ed027a116c6728cf719be03ca4eec425174a267c4ce8b9107e20fec5d68bc293b30fb40b949c787da276a4e2c13d113d11e622d813d08f1169e09e85a6904f109441346e981fe1ba2229c42501fe05b42298cca88d703fc235447181fe11c2433c0ff10cd11962128464937710941fd428582da109414243f9884a0fe2369c16d01fe10943698d1688d3109407f816d08d121fe0b6842501fe21fa401c42502da200a358c42502da1ac2375c16d01fe1094375447782da109407f847719e126e60b684250fa91bbe212816d0ddd269e212816d08cd0fae212816d07d52656212816d08bd0f2e212816d079511be212816d08de3002423c451108d20be228882e918b109407f816d118920961f68824883b0fb420e46cd87da1b32373c3ed0dcd229e22d88a69327116c4504991827a11ea23fc13d1a9a11fa4c6c45b1af1262e22d8d7a8ebf148c292836a845f1d7c11789a2922f0da4488c23905691e0638587808a3f054402c8156826b04d409c8368845b268c11682f30531050628f8609124d04fe09f814106d11b6e4888917136d18464cd8149094a184236bc6db0dae0dca4c1c9a10cf61afc1f747818e62181c381423f847e26a2055c0ad139202aa34bc781147a1a5a141ccd50506335a03ac075134125ee127825506d125ce4cf892f038a26e2174c9a505ee0ba214fc9a305ee0a7a39bc737134925c6599858b1661125e4d18cff0596125a0ebc1f303ad25be6d68d931b2d25b638c857c87cf368c1f38da492d705b421283eb006a119c3308ba492c733246568cb492af14d43bc859512990f3e396868b079d25563c3878b06d51a0634089a0928b) (q (ReplayFast.packedGroup 6 0x2c2e2e1864691af2e8c46b899e898b0c7c4cd899f07ea12c439985590c7613dc25a86ca83eb07d426249af89de0f364a083cc838b267c0e289ae88b712fc22d488d911a152a4e7c6030ba2273a582c9ab086223d4581c6ff0f812bd601e85d702ce0552271c50109c5235e4dc8af48eab1d5446b496189de2582580c3e906e22bf669382d51a512bd601a88db08e52bc644386cf89920962355c6ab0d9d28266938d2907d22824171466b822a12aa331c6630cd60dca2bac14d029617d42ba8a1f0d55080e0dd82030c9d2b564d884890e75252e57e889c8947252c2514acb8212055a55dc4850aa10e7e1cf89a8949f1afc35e88fa8a8b1f7c50f87e2873f26ac52781ad0d020e941cf847713350e7e1ed878907ba267c4d084ef07460e7c1d283a714ee1f3425887330ad2151411f8695150e250c0f58719087a1a9434c81090c26147c26483b109ee0e1c4b786b8949f293c4d4469b8cfe1a6a527c3a3135610c43e041ed8fea0dca0edc1db03da074a0fbc1db03ed27664d58413084e1eba07fc8c701fe1fce1658cfc8ef31afc35e80b30fe60dca2cac7790b29262e2098417136911de23b89a4929b13bc4ae8af102a121fe5658af5160e26644cd8b1d12e221fa3a1cacb1575119e57a84668b4f2b544a6447995aa24c44ec447395962bd4527442599d62b2c57a85a682db33ac57a8acb08e503fe6758af51596262c23c80ff02da10943a18d3e87db2b541f640f399d62b54079413d99d62b5409e417395ea2b2c0b9496b95962bd44b54aff95aa27624e3cad5138d2276675889c88a72b2c57a898b08a521f6675887c8b5333ac2d4428595ea0a12369cceb15ea2b2c4c586d295fb2bd4565887e90072bd456588028d632bd456586b08dd733ac5658af513161baa4dccaf513711bbe57a8acb0ddd269e57a8acb134d0f2e57a83ca806b2b2c01a446f95962bd423748479596211a228cacb08a22f745fa48c599d62b2c57a898b118914d656a85348b2b2b542ca4afb99d633d257ccacb17b52bde5658bd895e733ac67b447d890a11f2578c887092215424b0c88712c12bbe018857695db225c25389ea95d713240f14ae9912e12b43ec4a8787de2a1a214c9ab082610a43d74ae7883618f216ec201097e0dcc16e87828c7b0d8c1b687ae899718f4265850a9537122454d81e293e726ac3d789f3080d2b9629085f50ab5130613784c095c70b7c28744ab933e1cc4255899093a31af44e84a878f561a7c2108a86805f00f40174ae19546179256fc1090af127c644b856888ef0c442d2435b86be27c41ad810106bd11a65658ceb15ea11a444e8a0308ed255e56a841d12ad2b762a487b095b712c410b85fa9303267c258892f0c9d1286250898095b3200456bc81308ad023649089048117023404581589407280c6604ad5935237bc21e8df0905f2b2c5ed882e8e8f30143a340b193360e1c0588309062e03e2569c9a10fce1fb426484e90a1e12f2568c115087a0e1225ec4c5143612f2567c60b0256267a287c5790a1e1eaa566c9a30eae2ac2565cbcf0d022f42564c9ab0836101a563c9a505f6152a562c9ab086e283208dc11b095e2ada506c9ab141a1f0202dc05b06e12b0e6d38d1b1b2e34c45504ac18622266a55fca211b352af640e86e895772bd4330899d0342007c5274ab9933a007c07788eb020e05521f5caf513362c7c42783ea956f12d40f1499595ea2654233498997da2ffc4c447e58962225c3f24ab5985e338c2308ab38e3a3332558c9a3110e13bc3244aaf934a0bdc3cb47918f1e1e441b54a0d941a102a556c6830d0a0daa4cac995079625c458f4a0793520cf411e8a0682070cf408145b18c1a16c2555c1eb02a10b6e03e82da88f7267401c847a88bf0b54439845e955304243234aa799c605f466a8cd70fee32d43fa85c5154b115c60a8c2885b70b6c06a4aa380c22a7a550c65d1b092a7e1c3896e93271dcc4c945a79316169c21280ff02da1d0c6a244579316115a239c98b08e51ba64c586e888c3262c230486593162192217c98b085d11a64c5846890ff262c43f4477931611da22fc45f06e12a7630387310c9d15161ed854495371eac2bc854f0376143a32bc2bb05720c7c11f87e2805f0134017426b84d6195a0d4c03f0352069a030c2bf00c20ad254cc999110e12342a840539336014c3cc4a978a421c2c3814a95826e047c4cf84b11321273e45289ce929b341c690889b138a22dc4128535129a16543bc86e71b56366c5108a5d1a6a234c549c7611a250dee60c87470ede0dea548c9a10d2a1a7a547c99b00a60b1a410c3e905c6000c1c3481f89921cec24589b0847708ec410881f12e91b5e36b89a086cf09c45148366951b1cac522836b0ba21ae233ccbb90cf22eea545c99f09621cc432147f799aa1fdc66b4989982e2f8440040e58a2603942bf428193121ccc4cd427f99aa335c140827e951318b450eca1d0afd2a1e1ad810982122682389c149029a23ea383c7070e2626da542c00506e52a0e27f8492950307ac2bc45eb99aa17ac66b4a7f8b7a1af432c85ee94fb07144de4a7b810a0c4415a41e583be26744a081e494f31b04359498b986e07ac61a43f993160fe44f78bac87f30fe45e349ef97722eec5d289ef174529de12389a8924f149449345918b22165c1b94a75933214844cd47c38a06) (ReplayFast.packedGroup 6 0x58c0e881970d0207fc003832c82c726744d481591332077c3c48431065a058c11c87c10d0206d409681d303fe001a0b1c9a1135226945c98159065a30845f0846713aa2bdc5f58a311852115c5fb81630d02267c4cc8789086236cc0bb831113361ccc00341778f9237740da81b31746267c6608b9113760fe44178af917de216c610842f0ede300c60c8c2d08c211c43a288770e4233346718af310fa2c244cc8d13133a018415f828f19fa342c68f889b02ee266c58f884f0da205cc6568801196a207466486e919be208c57d889d11a622bc209866908fe11e43a4842515fa06820bbc6810e66001a0b1c4310f8105664ce89a9134a2e4c19681591336058c3408177024a17740ed81eb024a0f8c1eb8887134213bc3c4843114ee1f24210826f0f561dd434a82d1047e0dbc3ef805506c6096456a892106bd05de0ac8b1f07962e445d187d3133e26744d489a517260cb44cd831102c61a0466089bb07f220bc57c8be117de216c610842f13421dbc5fb8c03183230b423084710e8a21dc4ea8af717d628c461484570e4233346718af310fa221c27787891b2610c46d98ddd0f9210840bb836f04721b246d186ff049225841498796849336045cd875713a2264c34c81eb02121f546568d3d167105de21887c90842377444389a109de1dbc6c98c2117c2344c6d986d9140a0a3c6c0832f05be14e416a8b3b006a200440e86e9196e332469e80f282c710c43e04159935226945c9832d134213bc2188a770d362e6434081b3036a2e745cf823f04720da41bc89a114ee1e242a286950fce1fb44ce8125110e13bc21887c90842264c34c81eb0c2a0424537817702c60d8c5658159124200e4248802709b61f341b584f10aae09225cfc99d14ee26844d48431134a0cb45ce812507c60f5c0ed82d189de1f24210898b081e0c1c168832e973b13bc34d8887133e2a540a0836b0ea22e6e3e4840f084217a25ccc4310f812a564cf873315292e5e4cd87330ab12e5618880c305692e4e196843116fe1f025c6c98b06b928164b08a05126d03ae59980eb16612d7e2078cfc969f021c32b4b19806a2d7c5dd49df96662cc45a780ee85a30b4415f436388621f040d981b512f6175c582435d86c6277c1ae4aa195420fb2016c99b010a2c6402a802c971713b443c832e9713108420d85e8970f07ec2d64b85847e15120b4c3cb172226745b6847302d22c240518934805b0ad4016823f077213243ef444f8782105c227479f83f20762227c2fd03d2113a1adc0dd01be0d6c25b469789fa1a5a3cdc79b0f3e09425c1c7570fce1eda368c97b0da108d64e1804f04692b8e210841b15c52e0648984ce8bb7176c3d54b7f861a270c2d24a638e8a2ce2267ca631341070e4ce81250386133a5bec1eb0f552dee4e886b696bf2e445af899c96f300142c84b199632266a5bbcb0713322e444ce899b163a25c42394b75935606b45064b7386221e5a5b8c9311b352b062908ac10e6d111e02a8446968b2d144d24b578082065c0b181a6846b06d437f833504691d0e5838b9116ae00d4002874283db335466b87f703d91c3e000870e83eb07d42a8435b820e0d6a5b7c90b132a275c5834b6d972226744cf8ba507e22d324f3c9e715f52dae6648b5096d3063449a4b6791d60634183806096cb186c4864a958ba22a525b1cd271a520b6616882d913692cde6608745166d013e12f804e96c30ee41b84b5f806a11cc15e8bb887130dbc1b6838911411f564ce83c30fa92d7669a8d0714ba346c23f8a4d08f12d6e61684608d572694188873680631aac2fa8030922310c4488836896b32f0c57b4a4b920e292c4814b57960e26645c8899d006a11cc0ba818096ab1d345dd4b53860e0bc43cb4b5199be2bea5a7c3b90b212d363e980348b5b16b44d24b35808601043d841a39a4e34a458082d905a2068a56ac88715a924364848a3912190a0e68982831412338c4418af3138a342c45b8d1f16692d2e01a8bec96931cc452d4b47806a200222fcd271a520fa422f4b4586221cda2bac4f70ae92d0e65b8cc888bf21e422f4b41910e13241b987570d392cfe4008abc967b337c57d8d0696772ee45dd81a10762198a59ccd1318060dec61684610e3a2ffc60a8871199a30a4671845715e632d443e8b37999203ca59aca23138d2cb65108ddd16591f563ea899c965f30a422b48a1857e01844504b2d9b3636ac4abc6e712ad08d611a8220929b2664385894c96571bbc3744b2990062af24f0c8b7144227844e34ad589922b52593c4890f652c9625f89eb06e6132452087570f092c8e4cf872b08810b9e17389a490c708fc4b747f38952193a209cd091a36218c3f98d3082a72674209898b031a079c0a94b2180fa00921fbc19106d612b41fb4acb8f561a640f58aca95bf1d7448c8ade893307c421c4495892a126258dc5bd0d3d2c5e4cd80cf162e032a58cc08501952c5e08b892a962b24fc49d89b684770bec48c89410eee1dc4272879104752c4e1b58b1189fe1a5a587c8fb144a16ba56fc5bf11992456411889c8da30bec47445e790c20cba2bbc9a112821b42101c2030a9d0b3e4d087190bce09141b940e39336225c2818576812b01f407182cf01290ac618f8675056215a2345c2fb122916264ce848d123e16221afc36306be108456f44e38d16138a586c9a11282))) (q (q (ReplayFast.packedGroup 6 0xb201fc36f149500b65c889bb07f220bc57c8be117de216c09e8b1f0796275457b8beb0e8e21944d2899b062208041698d8113520cb421889a11a2626746d98ddd005a0f5c1f283e319821d1422784290b1e24ac67e8025010a01f45fb8a310ede30bc230847110ee16a40668b6d1002204c22b8721199a338c5798d0b1a3e226c01f82ab1a4e34d42358aff144219a46988d1b1a0e2bec66f8cc9196a32b41e185e305a100b64d2813d13360c4410082d31352056419684311342267453b899f0c0e1e2422784290f5e163c3e08421005a26744d28201027a08d44cd402d82f629ec042823f046603545c5802d03fe045c42a8055019e2c5c078835a82f710843c4899f13360c4421889a1133a05ec11982390d9206f420f87370dca01143ba83b90bc6248439d41bd933e1e24303899b0622241c49085e3008905ee4cf872b08421e2430383110db2018415a8b8b010e09c4264817b083e1cdc38081bd135a248430c873b0f721d44240417b88422e2c4cf87890c0e241c49081bc819b05ec0bc82c6807f164c1f189e507ae266c18886d9043a100c5b3892b071200fc0248067058e03340f888dc847b079c0f88218808b266c25b81cb0dfe276c163804506e106f64ce85e3133e1cac0ef81cd00b20d3c4b785e50ca612a40d4874a82ab26741a5834f029f055c4e48154827b26a44d28201027a0f8c19684310f821ebc214899d089e04940a78b530319058e4ee8af6829f26740ef814f126a0d2c01c8482829f26740ef81a702ae00e41a78482827b26a409e843116e904f65c889bb07f220bc57c8be117de216c4ce89a1135205644d2820105a612ac0b184ef07f62bdc5f5874710ca28c4617846108e22e8c23387d3144a13b44cf87310f120cb42188a770f5e053c218858f19fa0cb46ee876f17ee267c398844f1b02344c53b8db3047a0c3441d84a500c234a413d82cd195a00d438e88011026115c65a8d3d0279053e5458981096213242f28855036e045411f806108062a8c3a6834b069e00fc0ef814e82c70cb453b84bb0f1210c43d784210b1e0cbc3e0899f0e6226840de82c115162a540b1828f12ce25a43ba8b8b10ea1c14285865685830c3416044bb8862267c398878913421ebc2c78421065e12942588a950bca058c37287ab0eea1a5442a81b7047e0b5c5518003132511364ea8af682c71dec4838163047e0a6c16b844d115219c445944a5933e08f4186883b056a2e2c439808704e20dcc00184a515c112ae0ac86071352267c1f2899d159e269410082d3065a10c44d0869708ba12ac27784bb11c22fda25dc9a902b2181c4cf83e50e8a33045c889bb07f220bc57c8be117de216c4ee8af717d61d1c43289a10ede119c5b687ff182a30bc230847110ee080419682d30862364c29c8d811a2636cc400881308ae1c846668ce315e621f41c244ab933e164c6c9875113421dbc3a28be113ba2bdc5f58cc11a2636cc3d7858f084217a4443846716da1ffc60a84ab16ea2fda255cb9113760fe44178af917de216c4ee8af717d61d1c4328c2f08c211c443b8d3d133a267c1f88ba50a7236046ee87af0b1e108467e85e90b5222244438b731612119c58e8b6d1002204c22b8721199a03cc6648cb5196e32b437483c300822ae437743859a7a37743e080f3199232d44fb8cac8653338457d42d39352056410089a5065a10c44d0899d14ee250448c875d06522464196843114ee1e2448688bb0f5e163c3e0835114ee246448688a3114a06444d0894108621a5c1b7861b06f212841c282d309da12ac03b86fe895712b439684bd09550ca64cd83110f12243445288bb0b1e134c272836f0c36292c4b38969083e2dcc39b8b350f6217843dc823b02fe0ca41dc81eb0dba12ec2c9864286531a7c19484ca89a71ddc5b944bd90c62152169c9a10d320cbc34a82d313a10a3e26485450cae08fc14782b5065e0c7c43986930fb90e1653b83e50cd60e12206c2770b590dbe48c860d0c1e1e445b24201935626844d4815909a62664443870b09de10c410086810d06102420684210bd21d44556875f157508060ac89a9134a22fc2698431097a266c1b78311086226842698999110e1c2c277840f17361f243e087890eae10840e481cd0af20cbc4c9810905b61224100861900b112f64cc888713421c2c27785210eb212f457187c886df26a421889a102b2134c4cc88870e1613bc1b786810d06102420684210bd21d443d4875f0aa10dbe4d48159134a22fc4d084d3133a0f0c4cc870b09de0d7c543836f0862134c4cc888709de242c4cc88870e1613bc28487a91735242e4cd83110db20e2400189d10eae21cc2c78782917f266444389a10e1613bc53b8941140a24644d5843110761e2448688a511461d7c2a88485155a186c1378ad3169e26b240ec24d0b591e6e45f88bb12191b465108afe8d3701d4055455781f22e32269c32d1355037e06f832d1316134a26dccb516d505660ac89aa898b1dbc60a427585f609d21eac23f08990b4e16b854480d326944ce82fb00820b9c136897b00d20542168c99d03be04942c983c6859b2ee45dd81a1034a0b3416983d484f70f0c17d8041049a178c13d8274857f25ec2eb424989fa13120bbc90b132a23dc58341599352056424f832c82c7267c25885450f3621520acc9a9133a1e240ac899903be) (ReplayFast.packedGroup 6 0xb5450941a5834a26a2300c72b0cf60a4a1efc5e70992078c2548373097e16bc566832f060a1a6a1d3c99f133612c444b8601050218ec0c841a5834a0e7c4cc41a5809e0ccc4ce83b7134a22fc1ec83d1133e0f7c22783a5074e1e2417281b7063e0c1c18887e70aae266c258887d1336267c4d0867b0c0e1cc4255864b034a13b410d84fe90fb16d439781ff10f922fe210863c809f013c1d183dd13511e1e37f872e8747013c1d18786916725042f34275877609d2454c76f15ad18063988601124606445414275808209d2432c99f0e62225c25885fa905312bc493478793522194027899d1342250445483a507be0f6c4d28787133e1cac172831f0622266c25888310f8a20a2454c5b5026207fc39786810f12001a43ec681000d219e4c7866a8bcf13b42f34829848608541974787933e1cac4d2878d05ca0c7c188899b0962178427e8527092517864cf84b10f0e20a2128c25112ea1782432c04f073e2662431c8a714c920c64cf860714a520a64aa89230c75207669886688e970ff433446f98e42333236ec4ef0e1609ba149c5cf0d7a0a4a33fc039122119ae26489eb0952078a23eca290d71033e27580ce88db19ec4e8869e88d313bc385864688b71ffc26243c58cf6274435042ab88da20a2149c6b9145225fa11dc4e30ebe11f41b5413d94622cba08dcb330b222cc2027c13d009e28e448c8a77005a267437286f90e021bc44d0894105561e2448688a3114a186c0e887750c7208ec0c284c902362adc4cf817f0f3e27dc4d8423b83a22694169823b138106164cd8503112e06141fb41d19332221c242817a809f00b453b89a9133a26940e881df08b61a04234899d052630844d0876f172226ec1fc8be117de06b45fb8c0318322d6c4ce89d717462eb458489950fa615445f58a31165e1c84228885f08e227dc6568cb5199e21a40be86190f12267c4a081b50d02077c3b083c5159e074c0ff895b000e0cf40278039073a1d2c25f80bb0ee21e5a1e2cb09133e119c5d1884f0ede308448c8db312120d046ee80070e662c7c0b98801157a1b742c3888b078a0bdc11a446993361e24234812514de0cb4003446993361a044cf8733000e0cb222dc99d03a2246453b89a90e5e2b3c3c4890906821dda1e2cd3d109e33f46838d211a6a297423f84790cba34c44588469046a05d411d41d1934a1d740168999110e074434081b5036626843c4845709de2074179897b0a9507464ce802d135229dc4d289990526268449b885d134213bc4a081d103d6191c2df845a83a307442e0899e8527221c1498681036a06cc4d0894108ae24dc39f84bf0f1220c44bc4293930a26844a08457126e21843c48293134207e44cf831f062a19ac1e288df0cfe1cfa149c797052620bc205483192f6110a417ca11080d20764d089411062195443089e890272684341870b135d12f645184bc8f3f077c092879e8f0729f44cf475987961f4a33fc67f0e9d1a26666862799c6155222dc4ef1336140c2fa845b1336225c2ec81ff1309136e56b84db1a0d075e09281d68b6f33f41e6cccd19c618644418758827b00b453b813d134a16dc3c4803f13422c44272899b079a08d22e6c04105f6029a2dbc99d135229dc09e85b7065a1e240ef81d303fe1cbc34080068b6f2b3c3c48a4a81eb2ccc07a8b30827b26a40168a771332221c3ae891913422504277893710c204f43c4832d0b6e1a04453865503c61eec0dc84be8b6f10c43e0413d94ee115c48c83e5133e16dc3048789065a189c1cc85cd0d0206cc09e89d3133517362038293138116de3c48a4a8583268434182c08b63229434485b70b9a16c23bdc67b152d1dde21887c08b8b2d4419487f71046171455e45c1933612c439985c08eb333242aa8b511a3e2d723aac9a117c21dbc59f474b815e02a446780750eed1c4e4b18b508ddf348469a4237846e0da2374cbb9034a2eea36ec6ed0e8a2d4206fc0d901ba036c06f4523944a1e0a271c52309c51b265aa8bb88d2f04b40e946939772198c5dd467d9262366c29c8dab1186255a338c9a5061a16922f7c5bf0bdd049e4ce812715e919ae08e811914a10046008800f140d195e5bf89a48aeb15d44cd410383660044081447190ca11c2217c42f08e1194e43288668a6b10bc43344758a6a11d2236c53508d91866579887c8b0f2bcc686455595e6342a232c46515f10fe61fc8af888c330bc2304551978a2bda21ec43d1351054e20b8152859f0b7c16742dd85ba268a018c0311335035606a89a48a032e1c4d244ff882a2b2a169c2d31349110e22189a489a720744d244cb96e6269225ec8050ea9046e08c811a835306a44ce44bb82c21c4a255ca9d133d12964c6899a824704740914499865604a41db86a689030d0445444678cfa273a22bc9611345112618f80290a090df61be89a88827161c4cd4403821211221fec413092d0fee6988aa0879b0bdc3bb436f933624ac24c89b486b71fec3fc80b281df2ccc5988b7901dd0b4e17b89c0859b266c58e8971118900be12a802e85830f344d042ab8a0226b2147c0d503b100be093802e84f719ec381423596e6269210ecc1515ad08066908a00837b0154065417b87fa26620acc4f90f2904f627f855481ab270c1724085910e247404240cf90c21e0a066c0350ffd021638f857a805b26ac0ac89a10cf6)) (q (ReplayFast.packedGroup 6 0x36cc4d280cf048e2e8c4cf81a51492201440389a112321d74196888712822ac43c4874f1592163c1bc848506ea1bfc3d8824f0441069619689a10ede2fdc5c889bb07f22f845f78c031832114442f8c2116b611c44a0873f08621f241ac8355081e1d7455884ef19fa28340d981b51a2637744438bad0f121d1469e82030f1226844a0873f0eba2ac42188919110e26745a287b113d2069424887750db207ac11c893702a1080e58e83cb0fa615445f58a31165e1c84438823b133612c4399897b0e6e1f34101423b834a08ec6568979196a0b8c1e6423b90763302101c1b70486229a0d2c73f0eba2684277888710f621cc43183728287344c61081f705b226d469386d9061608cc16d83cd034232d45ac8b2f02832fac518412d933e050454a836a819f26a40968143019e19ec4d040cf933a17144d583a30786221c4cf812d0e56181c46f824706ce0db4196892113421c2c16f84ef040623ec25189ab1342267c3958607048e0d9c1b688870c0e1cac3c4871310ca28a435f80cf0d721d442e8823a828704b44ce89ab07460db416f8998825b26742e289ab07460f0c656832d11be06946d9876104f204b43408776825b26ac1968777133a17144d583a3078632b461089a10ede2fdc5c889bb07f22f845f78c0318322d6c38e845110be14d419688df034a2e8c5d685e7133a077c4d581b5074626944d085c5078632b4610876f17ee2e444dd83f917c22fbc6018c1916b61c74228885f0a6a0db467e8d81065a377446f81a51b661d845d18bad133e17043a288710b5204b44d58789065a07fc003412d83a6050c0968bb90bbe2d646608beb14622cbc20145e7960e26543e9855117d628c459789ab06da33f41e18cad196a05f42aa8db30ec226ac1b68cfd199e21a42d48ddd1a7a1e0c3a28cfd198233245a88d070d2509e6610899d135626843b78bf7172226ec1fc8be117de300c60c8b5b0e3a114442f853506da33f45d18bad161226543e9855117d628c45978cb502fa333c2aa88690b5226ac1b68cfd1a7a1d1413c8ddd198233245a88d070d2509e613b82788947263c25185e690cb1e2456a47139342256c4c78ad48d571d9c4f846939b02222c69088648b8b17144d5832c8b8b26ac1d189a10ede2fdc5c889bb07f22f845f78c0318322e8c5d689a50b8a2c1c4ca87d30aa22fac518846111be091c4ab86ab1332114442f8471034a36cc4cf87451356255c4d084ef110e12ec67e8d811a7a1d846108b2f0e42249c43885e70b521a4c01a8755196e05f42aa888b138a1e0c3a28d811bba33046648b51121634d452e8a2115fd1aae4cc8887134213bc4cf872b0c0e19ec3858a87149e080e2448202880734f46668ce30aaa222c4e28aff1442297469a8d211a0e1aac38941a5834a26aa106c20d08050f7e30083de86db0cb420d858f06da0d724abc32d15cd24de09786ff0f81177e12d85de924f0cb445f4865938a2192485c9ab065a3484683843116bd219e14988668a3f147c1c448df805a06944d5475597ee1d52288ccc113762e8c5d689950fa615445fb83f917e2300c1bd845110b6269c4c4846108e221dc2d48d13133e2cbc3908ccd01e60a0c664851102ea2ca465b4803972226ec5d689950fa615445fb83f917e2300c1bd845110b6269c4c4846108e221dc2d48d93133a1c746668ce301e615546648d1f196a22444e28aff1442297469a83e915fa28240d0851110062b5a461c99f0e5621944cf84b11516199432747a189ee1ae223ac99b163a2c62208c47508210b7e4d4832d05be1e0e32b877685bf268416f87831242267c3038a770f12241c016839d13520cb43008701050210c411a87af111210842d74783934a17164d485c50f4219c22e2c2df135226844cf802d0b8a1e0c461873308ee266a3c1c04f05be26a44d085c50f8a267c016878308ee266a13cc27905c91e8619689c30eed1e0e3c4832d14ee225c33588bf0bcd171669e804f13520cb43d085c5083618f22e2c99d009e0b7c4d489a10ede2fdc5c889bb07f22f845f78c031832114442f878318422d6c2388cc10e8a21dc5d18bad133e05d45ac8beb14622cbc3908ccd19c618640b0802d0ec236cc6c08cfd0aaa222c4e288c303fe1ccc4c28b1f036606d41e5897b0fa632b401a8cb51002332455e85c51046341c44e8d21116234d46988a5d0cba28846c28ddd07d91e8602789a9065a1e8420d863c8f43013c16f89a9065a26844cf802d0f120e743d0878914ee225c33588bf0bcd1e863d0899a91870cb44ad877690cb27d457f47a1846a222446147838f121e0c2d682df005a29dc432899b08ee1e0e16f802d14ee013c4d4827710ca266c4cf872b0c0e1e0c4d086010f42230e1968235117e0bdc2d74865933e1cac4d0867b0c0e27c44328853131d1e8616f802d134229dc18288c3133e181c58889f1152a12c43b387a103c5230e11a899a8f431e841fb42019a0e080216fc1a507ba26a216ec9a10bce2664277888705be1c2c34d84c105ba2a6a43ec99913421c2c33d89930fda2a6a42bc6ff0f3d1f7e33d85030e5a151434a86b489ff1b0c27f46dd916e341c4e38d2114450f462578a8c811f0f641e8899d02620edc199833b073e26642da844f0f0e00e40d3808f0aae0bc442b469b8dba2682325c4ef0e162a1a16ac4c906e6000c25483710fbe) (ReplayFast.packedGroup 6 0x27ec540427599822fdc6568a62848f1d743d842218eba1eea08bc50708d1011602289a881e727dc39740cf99821d1448a408f85ae1922022c08f008a19ec4d040a38fe21de2022c0a309a60112051c99f011e1cac12380cf1342028c402880712461e2407940a393421dbc5fb8b9113760fe45f08bef18063064228885f133e023c4d5832d0e8a3304022824717462eb44ce84310442266c58e83cb0fa615445f58a3108c211c443b8d3d0c0e2a2c6c980a3048e08844cd899f019e26ac022832d152a045c4d240a39b0214e41e185e304ea0e7c051899884eb36cc5068ddd06da33f42d48283199a1c8456b880113ee2dda051c789134a0e9405182750fde06da110cb4500890836129868a83531d74443891912121ec4242861a82872cd40574045808a26ac12140f386ce03cc4228a29107e19ac27886bf07a103ce4cf8867131e20f442088550d5e12bc2e8849c81470e9417240458e8a33046ee8cad019e26ac0478247172226ec5d18bad133e2fdc1fc8451133a028c04780450cf62682022c745198232b45c889bb07f211445d18bad048e26ac110808f133e181c196827f161226543e9855117e2216c5fb8c0306f6194c43b89a117c22fac51884610e3a33346718619019e26644d287891bba1cac4ce843106221ddc07d87c91a26108416a8d8106da33f42aa8d1f113634f44e280f31b0207344ce81df133e181c19687891b661cac00082a7052a1bfc4a2890312e600e4490891d12d21b9449a85e311861dd42158a85008903ce079811f0422083c4a881431242251448386e5090215e410688aa828736046d985e3141234d452e8a2115fd03ce3a28cc1195a2e444dd8ba3175a091c4d58221011e267c303832d04fe2c244ca87d30aa22fdc1fc8bf118060dec4d08be117d628c4230871d199a338c4ce80cf1332213c4d2831108621f2421082d506da33f42aa845110b6194c43b86190f1203ec6898d1f1136360469e89c50a721dbc6d98ddd01e62484483896912ce230c58f81731002364c56b838481e7091c04789ab133e181c196827f1332269421883110eee073469e899d06da33f46c0872b0bc603cc1bc84af0dfe2644327823912de06a445040f38a72344c12389ab04420cb4656827f161226644278db30e8a33046ee8ba306d62a5458f88028147266c58e84b107961f4c2a88bf11806216c1bd865310ee0b64689843101e6091c218899f133612c43958a0f01461a040a1899f133612c439586df134a10c43bb87c9036a06cc21088d90eea1f3410985e11061050e31d89a513361ddc0da81b311b22c143e683790426050c27840f39b66181c1968a8b141a1f246c98681084226845f089a51a7a1dbc5f58a3108c21c746668ce30c3203cc3c4899f0c0e292c48c86e50eea294c432831f05aa2662079cd8106da14e40798cfd1992155465a8d1f15ae226c40089c5006a2bfc1c08a2105c6280216cc805074d0b563c48a4b0dca107c31c87750d9d09fe04789a10cf62684277808f0e16033c4cf8789134a221c4d5824708620c443bb80fb0f9207340e484210d361dd42bc8ad514ae0424490851f06bd09e64d282f106121e5a11dcacd10f908864d58431014606d40d98203934a236423b41a584fe0ec42f5412d85e203e2047c9ab065a023c4d586810eed028e50787c0811f028c4cc808f13560cb44fb8404811f028c4cc89a5019e26ac123899f081a1e240968789081a26741d285b50fa2023c19d82e508ee07fc4d084670dfe0c7c4cd8379096215a41098142825b268407d8cad184226845c889bb17462eb458489950fa615445f08beb14622cbc65a899f1bba36cc4cc840d19822fdc1fc8bf118060dec228885b16b611c438e874510e2344c09640fb90862134424884b01f61f8a0a1c29506d504b66648b51199a338c2c38d1f11a6186444d8d3d14ba11fc4d28c2108f219741fe889d10461d5401a847502ea0e0418882e3130e16da08bc99b09621ccc21887c1134206d40d9897b160a1f341bc82130e9e12d414a87d881f71a5451a88668147033c4d580a31342091c4cf8789108621342188a0d1092212c32b88670fc628cc11d40a393560cb43c18c21133a26ac0d2839f13422f845c889bb17462eb413c899d135606941cf84311a7a1d145068d1313421dbc5fb8b9113760fe45f08bef18063064228885f18422d6c238836d19fa36046ee8db30f9e195c6568cc10e3a21dc66685a919c6155468f8891138a0b644d589a50862267c0678247073e28344ce832d034a1f2432b8cc10f9e32b418887971a7a1d143c4842113421dbc5fb8b9113760fe45f08bef18063064228885f18422d6c238836d19fa360429c8ddd1b66221c5d18bad101e0b6c10187d30796265458f8b070e6612c405180fb000208e409686d9042221ec439829712ea088416a40fb933a077c3b78bf7172226ec1fc8bef18063064228885f18422d6c23888770e3a0cb421887c9082e27646ee893703a624d408b80fb02850b666948d3514ba288457f4279963a0f2c3e98551133625c419684311a7a1d14506876f17ee0fe45f78c031832114442f8b5b08e20db467e8d810a7237746d98cc104f232b41e189f70bc62c1c6c9851084f32fdc5f58d931671090e2188657141908ee34a86b2844324842f142038ede2fdc2a88beb1b262ce20d2c9ab073e))))) (q (q (q (ReplayFast.packedGroup 6 0x26ec1fc8bf118060dec4d589a117c22fac518846103b632b438e8ccd1a7a29dc0938167134a0cb44ec83d707c618f420b80f5083633f4228885b08e21d1443b8ddd0f1214e433d876f1b6608dc56b8801024a077c5b6847302d22c243cb81790d2a19d211bcd9319c6155465685a91982360465a82831992344c5a887611a0e1a4a0edc9a913560cb44fb8776837734f45fb8be110022b5c65a8cc916a2161c44589c5116e271c6d58d9b1442297469a8d211a0e261c67e41a99336225c281872d134219ec38584ef0bb212942a184c0834f06a44cc89a50376213c022816713520f5c1f189ab009e037c1f28745198226744d0876f17ee2e444dd83f917c22fbc6018c1908a2217c1f881a9161226543fe8b5917d628c4230847110ee255c67e85a91bba113c3c48d3d14ee049c196802d0ec236cc4ec88bf04f218f41ef8557031a2e945b681f110022b5c3908ccd19c615540ed8b2b163e04943cf81a714d206cc44b818702aa100401c8055046e15aa0edc745198232dc6648b511a0e1a4a0ddc9ab009e059c4d489a512ae33f402283e50e8a33044ce89a10ede2fdc5c889bb07f22f845f78c0318320fc40d48b09132a1ff45ac8beb146211840dd8cad0e3a33346718555005a2c74228885f08e221dc2d48ddd089e34f4196876107c60f5c6d989d901ea11cc40084db0d2506ee4d489ab065a27dc3bb41a982ce01144d483e50f121d1469e89a51356267402789a10ede2fdc5c889bb07f22f845f78c031832114442f8a77024e19ec1968cc1005a1d846d983f1110e05e438584ef0d7a1afc34a835f03c60e2c5768b25163e26f424481bb07962db42ad87fd10022d644c4846115ae11c43908877199a338c30c8ddd12ae33f42aa86931a0e2d446648cb5158232b20bec2f1060e1e5a0bcc64b1341059e02283dd1351049e4d0804513520f741f2817d133a049469e81db024e1e244d5832d02ce19bc4528179100e12740d4899911ee1cbc0cb899b0d0207fc2818ae9095a21140f18267006505e64d089411bba0f945fb8be1133a0fc45c881770ffa2d645f58bff18421dbc4dd83f917de300c60c8b5b14622cbc3908cc1199a32b45538745196a33245a8858708a2217c23888690c320f746d98d130eee347c16d86811136234c12c8a5d0d2a11fc23c865d07fa033c3aa8b6d02f2065c4cc8b7709de2df42ee4167824e01144d483dd135637741f28bf717c226741f88b9102ee1ff45ac8beb17fe30844d0876f13760fe45f78c0318322d6c5188b2f0e4233046668cad154e1d1465a8cc916a2161c228885f08e221a430c8d3d1b660db467e8d0702ce1d843494167935214e46c08127008a0f746ee83e5184226843b78bf7172226ec1fc8be117de300c60c8b5b133a0fc40bb87fd16b22fac228885f08e234f46d98d9304e9049e02289a902ce2694093416782ce01120edcd3d184226843b78bf7172226ec1fc8be117de300c60c8b5b133a01141f881770ffa2d645f58a31165e1c84228885f08e226a41f28cc1199a21a45ff83dd1b6600b43b089ab009e076c02289ab009e059a0edccad0e8a32d45538cc90c322d442c38ddd06da234434940198032076a122ca491561076e00b801b078d070e671861882fb26840be8941135226ac1968045133a049421881db0eba24643c482450eba10c419689a513ca2674092872f089e065c4a981c300722cd43c3888904721e5c18388dc848b2664277888704b225e43d887e709221ddc3d7868106b20d54555899283b7049c4d2417d82fa30844ce804507e22e444d58b6f0ffa2d645fb89bb07f22fc4601837b16b626845f08beb14622cbc390845110b611c44d483e5198233344348bff07ba36cc69e8d8103b632b43a28cb5154e332430c8b510b0e09143b08805100e222c1fa8ddd06da242c4e28b6d19fa34d43aa8d0714ba033c51088b107f5091602289a907ca2fdc4ce83f117222dbc3fe8b5917c22fac5ff8c21134226ec1fc8bf118060dec5ad8a31165e1c846608ccd03b632b45538745196a33245a8858708a2216c23888690c3236041ee8db31a7a344c68f889b11a6271452e8a211bba2bfa0edc04502cf059c4d2417d933a01144d589a113520f941ee83e307ae2694092804f005a0cb4185899902fa07e416a85dd03b618540f085570f120c244cc8887134213bc4d2879705da10c412284210f910916122826f065e132441a836282fb268402289ab13520f94027832d0616266458383dd005a1d846c08c21133a0fc45c88b6f0ffa2d645fb89bb07f22fc4601837b16b62f845f58a31165e1c84228885b08e2330466688690ede34f44cd8b1d16ee17044b88755174a32dc43f817d19920ca416c86190b0e34244458d21138a34d452e8a21067601141ee802d0ec236044d0876f17c236cc1f28cc1133a0fc45fb8b91195a1d144628d310cba36146ee83ec86c720e43f1433b934a013c0b380448617267409281df11ee1cbc4cd868114de1e2400342df8a3626da16dc817101a33f469483cc85af2af43b789a081ff1b4c07f4127935610c44ce8125065a0f0c506822506c61ebc37f802906b2049a0b3c9ab086226844ce8125065a0f0c5068225117e0d8c16b86810dfe059c4cc803d09de09fa16cc74511390b5e4ce812516ad0b560fc8a70850732b43a28cb519c6186459b427f926a) (q (ReplayFast.packedGroup 6 0x17e448f80b4845708ac1ae40bd9a520fa417040bb9b36230205cc3a5134102d62dc896c8077036405c80bd017602d401d40b180aa02c21e2c92f15d50f0626485448753286c3da43a589d21dca1d1c32d1351038624980e10b010e266d58d9b144229741658d3484e709cc4d0407f9746267c4ce8b8f0cc22d3201dc07f099a00ec1b8438586962cba1bdcd330cb90db64cd8369009a0b1a1a7c9a90316063c4758233069d0d6e4d58431067a1f22159c2b30ff2108a15dc9a10f560d6c4c94065930a06d41b6405f80ca017c15d437583be17221b7cbeb180a0dea1b6c1df0d2d0d9e4d087191615055e490891f02ad0d8e25a83f6869f22842b5434b932a209c5d68b5917da11bc26289a085bb36ac37382dc867726742f8843e864f246c482405393360c54029425191120bdc128430b93360c4446c830981020092183c7ed14c905260a4848915c90bfe35888a885e3266c06c8b20829f053c4ce42ed8d8e03da067ccad019d0b7620e85950555092e4ce853d0be2092c3838a1c849726742f8853d04950b6e17f894e85b326842728b0c83530ce450c41a197722eec0d0899d0cc2267c29681a88197021c2b880ca80b724d4044805a83e30ea44d282f70a95039e4cd838701f201240f880e708710b566c9867d135109762d6825d13490ace05987fb08450a9e4cc8887091a153a13dc72d04f50a262d4888284ef08140044275851211f44be427389ca15da072c0e504db13b41e2424b8e0e18b211ec88712bd08ee2de846c843313bc2bb420f88c628b422a41d1910e123429b41bb82760eb20d4c19506e1069e4d48d930a7214ba0bcc68314c105a62d784bf0a45059e24e8b12824f049c4d24153935210c445641438e5a1bda008c9a908620042093c3150a19045e5f08beb08b62682086c469134103ee660887710d6335466b87f7199a1fd438e832701eb305423040f1910e2b72027c34112050116491882880071e24022800307ca26a2016c26d04e6152a001c99d00060f0c016804f100e29dc0b38921024e24344d0867b01f629dc0228127000603c4016804f133a0f044d08167124226a41f1890d0682276407a40fb933205ec443870b09de141c548864710321ee207ac9a51092210c07d84f113360154188827906dd037638e8688809f059c4d489ab086229dc0938003124200b44ce804f008a0f8c486834101e2268433d80f5022e2694188843107822484486834109960bc42ab80dd03e21ebc1a5856b047e0acc06880d7112e043208bc36d0f5e108416e40f59982267400189ab009e0f0c3a28cad17ee2e444dd83f908a226843b7885f17c22fbc6018c190ca621dc53b81270cf6059c4d48431124200b429c83c11b0201141f1890d06821d840788db307e22c741e58ddd06da05a43d787fd19fa10841a58d9316b216a416e81a90ad62fac07a8b09055a28c42398ab50375043602a84f0805b10343c4800314ee049c4d58167124224341a089a908621ebc1aa8a77024e059c0018921005a243415389ab068226a421887af021a10843e08681134203c44ce80450696045c4ce8003078629dc09389ab02ce00b4490890d068226a421887af069605a408684210f821a044d0804507c603c41078179034e1af435f86c310ca2664495827903a2155a08bc80910161db40a98117134a0c440b4834108621ebc21087c10d0226841f182a71256107c13c8557031a079c0f882190d861204125869900ea206c2778142822f26640bd811682a70d0453b899b0ad6120411f824b0a8a054c54841d1831a08f20d3c1530f5505e61078a77133615ac11f85450fda1f9c0a9899281bf051c2df83c4800729dc09381670006037c4cc89a109de1c2c4a08647021219ec3ba89a5135601144ce8919110e295c3c4890d13522b041a08777024a07244a640038f12000c13b8670811f1bf43808902800726844d489a514ee049c4d58167034e037c0e88bf71b66377469e808f0e8a33044ce804507e22e4458389950ffa2d644dd83f917e2300c1bd845110b632b432988770ede19ec4cc870b09de364c5f08beb1462118438e8ccd04760c44196877706be05e431e83890d7a1afc1a781250392000c5a0423b9b022ddc4008a3d15ae344c141408f811e2d144cd41d1949226a44cc84ef110e29dc1968957117e08ea0bdc9990a4a0742047ca77024e023c33d89a0811f037c53b81271356059c4d089990a42221c53b84ef02f6154c3d687a50f5224342a28341135205e445f8957011e274211bc45d114a186c0c2c99b0e5a061206fc78901bd05a6196842881bf29dc09389ab02ce069c4ce804501be26a4218875d123224341a087c10f5e1a0421089f702d2077c48c8153133a18e43ba84c9024a09640a88815155105a60218b35136220543f687e71326054e37286df033103ee424884b0fbd037e02289a907ca1d1466089ab13421dbc5fb8b9113760fe44ce8be117de300c60c845110be0fc453b81270cf60cb40b483e3034e269413c844f07ae155c0f8816713b206340f380df04321b0c0bc8b09132a1ff45ac8beb14621184238887712ae33f42f1863d0a721e2469e8ddd1b660c443e784310eee32b438e8ccd046e2b5c4008125036a06cc1688b6d02a601f407d867e83b7010417d80a882d301144d483e5198226741f88b91163a0f2c3fe8b5917ee) (ReplayFast.packedGroup 6 0x12c428f8401028206b417a86070f1a1cac34085230dca1c044d080c113421c0437281cb03921e34395899d0d020de4026802700ce0c7c2b98897155e25444d184310f5e132c312827908420bf43ba83971426042c5b4406789621cac4ce84f1147608fc3f78695128610f42b5808b08ce0c4415a88a1069e02dc03340c18dfe024c048826b036609e40e581c9036a267418f8897155e24443cb89a300fa030417e84310f5e000c31286d9021606340c4810f0b260b22135ca3b03ba1f9c34a8943079a264c33b85d50992173c1354523889a045c5b6814105ea2e444ce83f1006a031c4cc8b0907d606b4200851f0c0e1e34395899d0d0206cc0da81c9134223644838921123a244c08280190a460c7c2b98897112622644a880b308620b4403e8a37076224443e583968a472684258868109e228ec11f8695128610f42b58387076213244a8808706221f2a233ca3b0e561a544a184b109e2140c3b38601108a2a34233866a85eb269418882e4837b0f3431c40d78d7a1a5429140c78a8e11340a0811716da06b4200851f018e151c2268141022e2db428f86810e560724043895113421c2c4d2843108ee2d1403e878d0f2e0b6c3e484210172035c264810d10ca096408489210a9e002a06bc9a310b1031e39589a50d0206cc0da81c90396268438587970a1a1e240de82db133a0134013879901ae14842c5809d018e1dfc4d182f50b1e276449a842d031906f648885371342256c0da81b303f6154c1e285030379154e3c6839d134225443408545078a1904357843d10661f241b98421159a163a2a7c22f00b1151e18889a48a8b1e24335453781720f344c743c18f1227aa1cbc39704be1e341e044018a8a147c4978163022e2db41e58995163e2c2458389a50d021cb40d689a10e16100429e88e513ee14dc43289a305ee132a2a2c141125e058a29ec53d134110064d0870b035a1cb4340840111c627dc29b853d134a21944d182f7099514f605c83cd0f7d14de4d289a10e161cb41888aaf13461a6c27783cd0ed103564d2831501a914be25b838d046615aa296c31113490d3e1a780d981b201f406b45258992148e59385468a3f26a4196414198420504597451b934a2364172446d975a2d62230c14108c1045e4d08be1022e06b423641d7835a075a096c2fd0259016e054806300b514462468a6c802326a41f280108a0f26ac218832d081d14166018c1889eb173c53f44eb99821d145b544d3925e134a271c7230e05137e084810c8927000c4d143cf892626aa0dfc43d022a06fc1e744dd82120f42262c4c513390a8e38582a289b71cb428182668743267424686228327064c339899c811b0d041d0808c82b313ac0ac44d9910e1362269ca5b133d13361da839f07591316246857c869b26a447a834d00ed05662c1886102b105e60bc89a0872b0dcc25f8acc84e726843848272871f297432e82d588fe0b521c6c38d071e0e5449544c186d6255421144bd83fe1cb40cb44b38ede2af216ecd9b11720b72189c7d906261f82251c99b112e050a1edc9a907b60ce42f644938862168a1b0c32d01f20d82088c11106f912464cc895d0e3213bc51582a6828306b44d08be1028112062e8872b13a20fea23ec1ff0e56074a23cc431135111be21e87c0858726a4161835d134911b65fb876f15b111a64d586ff0b3d1126494892d0165012602482c687a7094c0dd42a1854211da1d4c4210f5d0e264d586ff04550da600288ea86bb0a844d54353947e1eda161c9a50a0a0b9c18882f714e90a8e4d084e913050a8619c826104c61bfc20241dd8fda077214fc35d13490a2e6838d211136271445b8389138d08b63c984bc845726ac417840a844f0cb41b883870455044e08a81130d5d07c64ce85f70af907a602a84490fb1079e1d487b880e70c3c004405d80ba17f4303899f133a2b3c1db810513462694039841b135501ce17b807280bb01744d14105933a041c0c5814e80bb269417b85fd133a0edc4738901159e181c4cf818f0032053c0f8810500ba106c4d5405d844e0174187879680bb04140f381e9134a0edc16183d300ba01bc14588d905d2008c1518a66844f0bdc14f82a100de089c46c802306d1017617b822d053208bc1a985cb0fde01743dc87b5143602aa233c4df09ea1372232c1290d4d01fe4ca807e88c725ac239899c88b705340a5884f0236266a222c52109d6221c2c1848d0e22156a21cc46517720fe44dd8b91171e27b45dd442b9332010c222425185f6094211bc8a3046d0a3e14789a485ff0bfc4d0416982d2268a005c00b0d390d8e22e83628697269c1a54385934e0e120a4c1470291011608c804481bf058406f436588da268209bc94115bd02d609b80b485db0d9417641a9835226a213ac26904e9076e0ed89988287050c4cd417d82fa2692211c605105110362e68998880b1ddc4d544039166268a200c72d0ef50fee23e86b6819707fc065420f841e266a1f6c25f13f90c6640384e28207201c58840bd801e040a010c2db0631006e05e8d26802f006c00b81a0803b008400e81a0843726a419684b2830b06141b54217842e086c37086f50f55028604980a106ed0f8e03b836887bf360436843d191da26721e6c43d0d49082e1dc820a80ff235c03f43a5845e14da1aec8d90f890b8622e836b0f22064448740b5933a))) (q (q (ReplayFast.packedGroup 6 0xad61e587fc833f052c0cf4217842a085a0f4c7831355014602881e885531a0c24042a586960bfa121c2431355086610c89a083b306d40ec411f95de266a05ac11f01690a5e3c584228163051c0584287935226ac19689a5050e093c12a86ff08090a1e4d282fb0a95067e15285bd0c5d03260648c21033e2fc42178b5b17c20dba140cb5b085d09ce497866e84d7134c4cf42698796209a0d1cbf70ede14120cfc45117e2216a0cec1a3033a067c5b1425f83be1032119c6b105ad08c66608cc913cd088e6c0888b138a290c1ef420b951226720f8c3bd029d06ae26483530a4906264d2831105d105de2d0859d00ad05ce444823482e30fcc33c805682a7344c24b411d960626aa08cc67b0e0a138a08bc32b04c2088c118410f934213b4586410b87e2267a02fc35d135100964cd807d00be009207bc70b09de2b9206fc8a31342186c556827281ab2d441948a031045002619083e10011034e443830681a324942b740c987f210e44dd8827174605dc5c740c784a60eb2062ca5f02a5030e4ce811d0232249424381f0818307ac38481d4816f266c18880d08163058436b40a594ee0f7452540a1910e144204bca2105b902464cf8ba30cc211b201bc9190ea600da045c28704d2194200dc9a11282006a044cb49133d01fe4d282db138101a603f8800803726843428958802f082c00d401590d221c45018ccc8027268400b8b1d0796113408b8b6d02822ddc28f8b91133a022c58484750fa62e8c034801307da2692009c069002a1bfc009808903f62692044c5ad00d31e2400b8b1d0796113408b8b6d125e2ddc5c8899d0a3e05040458b0908e6116c599899b0e6201a42ae856112a2132451d4069802e2c741e5844d028207240e681b5035a26943c4811716da24bc4cd8b91133a147c5bb808b161211cc5998b310b2e116c3988681050201a404489a50962116c59882e9063e06dc07084f10fce132411f89df12fe10f404840899346028418f856500421e5c4a8809701de022439d40a18f1224bc258845b16621cc42788a3b016e08fc3f384c913be25fc21e82b9017e0314001862881132484044408b93361cc434085210e161e040ef89a5035a07344b38969096215d4497878913ee028438584ef110e05240458431135102864d182e9063e06dc308839308261f9c264850b0a76143c191897e81230b14428403597c20dba00bc017135100ae18f851a804f26543e94017802e009c5848995089a07340a04017804e005c0158476802f1bfc013899d002e03540488789006a04944cf4091804e11340e68140806b0f2c58f8001159e1ccc49784b1024a18ec2f2851d022a02943e684310141005e01384770056024458f83cb089a045c5c8802716da05c45d187d3006a26744d08743109e05cc0a08a7700f6147c00b86fe8123009c4ce80b1004e035404840b1825e1bfa048c001133a2b3c53b81ad039a04940a08a95089a26545848b070a3a1e24052831f0f9a261c0488492814b267c2588733126617ea013c027134100be28188970b01009e0138995160e2c241e58b1f08022e444dd899d134a00bc0f5870b0e3e1c5c2a685410a92177453781d30282267c5d180c9036606d42588bad01622d642b9889311321f345dc8bbb02ea0e04557878d138625ec33680c2805f009c4ca8b0707962c7c4ce802f0e6612f44cf402f804e265458389a516120f2c58f84010a3e2e444dd899d0d02029401389a5005e1e244ce8b6f132a2c1c58483cb163e147c34081c9086214b411a8aaf05b6268c2778149011502964cf8ba309622eb4060899f0d020c7c2b988970ace15b43e68aaf0f1a268c218823509de1cdc01080a50ab6122406389a309de1e34340808a818f174c0e98951138614f45ca84c917090306058852112660c44063899f0962140c2c0853b01821f9c3b187890fc903062c286810bea274406040c788621e2432b84f10fba08fc2648a7b056a021c14b40c393460b7c15440c18c261e9a058c14116b2077c0e980c30192174c4cf868101aa1e240ba84b114761f6426487e70d2a00cc27b858309d21e5459d8435106e0ada045c7af016210843f38757021a0424005402f933a265458382fb005e1bfc12788e8808b1c2c277894101bd009e5c8844d022e2db40138ba30fa6022c58f8743018211dc0148141163e045c427817303960112060c44d0dfe050408b8b6d1722009c5d187d3006a26840458b1f0e86213c0b9899d002a100428f801681631ebc2108992808b08d404e82c6802f2ee45dd866d0cce06ac374838102ea005c4fb84770f122694000801311b202440588311008902c64d2870b0d02113c058896712d209e42ab8317085a2abc3d789a3084213bc06040b18c0e1c2c39586810e06241c0e585310ebe24842e8835f01621792060c993099e21b456640458f1201144d286070e16095c20f84e11306265a045c44d0282045c5b68b91004e2e8c3e98035133a2684200851f0d02269423b878d01821e34340825f0115030637f825b01171cac30384d30962005c060831f112e10c4551823f0466022c42a40c18e56181c26984b1147615a45298695047e0ec427b8435153d022e0a68b3a80cf1fac3f482ed01a603da00ac00f002a1bfa013c9a505ea009c12f825b0dfd009e226811716da2e444ce83f1006a031c4cc8b0907d6) (ReplayFast.packedGroup 6 0x3d423889ab135210c46ee8db319fa016c656874501f626644d5899d135210c419681df0f9228341aa835906a211ec24140fb9b0214e469e80fb00262832088c7750c7205cc367405b933a04ac4cc89a5135626a4218830903be016a06fccc10df2037a046c08d078d00664d4833102210016295899d03be049400c872d13520e1c168837d087a06fc00284a106d506364d4832d0bd90016295899d03be049400c89a9070e0b241be8005022a2dea0bfccb71992279a082c745129503ee6608d1301f62acc2d48cb516d6025a02dc99d13320bec02083c300b502364d48105124202340cc852a816330340588c0a82cf05140a381ec82c7268c25f83ba82bb00544d540df8e8a189a053c76f17ee2d2c5ff821d17c22d1a025c3fd0cb900564cc8015085601540b38999002a267438489a50856170c48d84e30bfa29cc021817f0afe144c340805502ba287c4d480df13460bdc0e581c9039a029c031804b030e01d40c981630329059e4d2899d0bfa29cc02181b5036604ec4d488d908620ce424b834d145d058e4c18a8481bf26a421885fd1236266438487890b86250419683e101be0d9434f849b152201d4193868d01da23544b38969060226dc35486ad0c56166c17d80ac82bb00544ce89a513321c242e1842b0d02266c11a818905b60bec4d18a9104b1054e17a803508c1034e13a813680bb259c4b482b2803716a40e0888b138a1b7200ac015134626a4218858e802b00544d289a906ba126200ac42b134a005402e80d30f1212b425389a908621a044cc832d098a0d441ac835500ee054c0ae82db04b21f1c34a879b0036095a0aec99903921bfc372803908f6071c58641538eba1e2448c8447120e0f7c3da8929125a139402186ad0819034e21589f7133101764d280151332266c11a8789031211dc16d82fb134629ac12c817f0f8e1a5402f866f04ae006c45d401581a600543068167134626a442c40159a2610ac2fe801316120adc31f816305ea0fc45c88ba5004e2d2c3a382ed10b6118423880151472266402e80d3085617f40098b09056e18fc0b182f507e22e445d2802716961d1c176885b08c211c400a899902a610ac4fb899882a732b465a834b08b61e240958a390bfa01cc3a289a9094e34f46d9819b069e063c67e885880bb268c67f82cb0b52220c02e842b13ee266202eccad196a070468f8d3500ba34f43c48db30336054c6ee838e829f07ac31c4073934a26a424b83dd067210c422783b713b20d441ac8a17029e0574039817d0319066e3a28b51062e332401f8cc107320044280418f9a26347c44d8ddd1352341c46984c51a360e3c1ac83551a62053c0c7845e81a717f431f819b133226944cd823503120b6c17d8789134629ac12c879d0f46034a28ec6bf0f41125652e84639bba278205dc9310175111e3de87c7149503be231899a803b007407742ef87ba0ce4177442b93520cb420243bb89ca201c1974167845a059a177c1290775034e4bb87b1088e125421540bd81a61d443af400b910e10c4277832d081e13142108579132604243ab8acd05de002a036c06d0179035606a8d0689e32eb41f543178f8e1f5c18b44e3933a18d44ff44d396a20d7a1efc9190c3624121c0cd071a6a346c2358d310cd20f7a18bccd709a509de216831704ed070665a838082cf12b40b341b9838206e431144dd845a059a074c99b070e03a407344d7933a170c26b44d399822daa042c96701091316218832d0f5d0e061a583808517268c67f828a843f0e1c10f40db81b6267225ec431044a047206dc5c301b5125e4d5843106721eba249c9a908620cf4314441f8e1a15ea206c9a112820fbc20a840d0d310af61de8ba3133e2c744cc8b0712e226e415e40979b260d3c20f8d1f0596222c69a89c514ba025a16acd371a621d2433482d4861326a4196859283f7068c5f1836e824f266c4d2830d024e0c240fd4489883627ca151c2a31341121e4cd81f9151d120629789a888eb236424c433b86762672239c5f116450cee384833a827f06d409f42f385b60bcc2f44467996e1bb2231c72d0f85097e12f8998886b0b745a3801f0d9108ae210822a857b2d2c5dd8bb913362c7415e843487770eec06343fd9a260ff222dc1c3089a0d4a228c2c501222e421decba307790e063138381089b280c66442cf89de0b3a21cc9ab086e2dd221acb4b11b60b5a211c3330759036e4ce8925098901264cd80db00910b161628b590aa227bc013441f99fa268c6c985a68827104c4d042c18dc20b040c844138ede2a9213fc99d078609fa206c1eb09b910064d0822d155a0dac2dd869e87f3266c58e897113710fae5ac865f05690dc65a3865f05b906564758371032a082a076c92501d90f863d789a10842170c50a42a1934a0a844d540a3814627421b3c9a109de25041b343cb97fe03d215ac2b516b215444f78758877b09a45d6855101220e5e5c88758848b09144d1410b85ae2d2c5c8866102162e3a122c75d1282091422b428185da0bd442d81a30501035e35f80d6850b09a4142438199ca15521afcce50b0d0d4e6728618869f338c2c340158e4200521a5c721199d0ca638e8014864710e45f7432188722fc2183c43908a10bfe1fc8bee85eb0fe45f842ed87f2114216fc4630ffd0b76231880085af118c5f642c5932a1ff215bc995104d)) (q (ReplayFast.packedGroup 6 0x23e409b40ad9336225c281872d1346083c0408941042e1352040c207010100ce4cd8503112e1efc01984d5010327e44d8406f934625044cd872d000a140c44b84a301de047c0ae853b0a7e150c02280f7097e020202fc99b0946149c44b8503041e1cb433d87bf006613543f089f90b2e1d9c1fb80ab073601bc14f403b934a094c3e2402f934a26a4017805f093100be4d483dd134a19ec002899d0e12170c49284d711fa23fc478896912ce23e444f815d0a26078c3f587e90fce1a54017894101ca03b2017c04309ae26742e1870913460bdc55787c5075619dc1f78421127201d414e8299049602b405f803a802b1cb44ce85c30e1219ec00281bd002a06c43df4015933a24942e18709000a00bc0dc8015091a15ba017c72d09aa144c0cc86fb005d06fe0a6826c837b06f426d4009885a081400441b1879a08a20cdc94714f106664ce848b0361065623787bf09b613520c7c38d058d06362538585005d05de5fb876f079503ae4d5832d195a006c009840480371d146608ab30386364c29c8d811bba32d427580bd05161d8400d885919f9009624489aa803f007c0758226800b001401289a9067226aa0a4c3b507a500960028025134a05dc002818d000a00940a48041135620b44d2867b036606d446c82e7123e0c140ab89a8831b0f3c4d4417793461f14130826308d1055e3c48497029f207c21084b8829300140a489ab027626741db89a5036606d446c86a7135105261e789a8812f247c25c881e804b19ec00289990e16052404b804109de124401240979346141c4d44025935626944cc899b168a11dc012878d04c2098c16d848d054e1bfc0bb8b83080e0c2c210839b012e143a0a4c005133a0edc4d2814907ba26a20a4c005135604ec211835d135104ae2228ad481bb32b4660874501b9006617e899b0a560064240830a82231cb429080450aea2b52086c0410cf61c2440f8145029a13b435f8365150e18741d24099996a13aa040c75b0c91001600289ab13520cb40f44053934a0c34172825b1382266c243805303f202640408135051d036668980d881d30d541a387ae81b3234c05e8d1e81a3344c44888831a3e0b2c67e81c0817b0d3c226835e814b26a41f2899b063603a40c64097910e02f40fa4005800a26ac0d68ac480fb181c4978a4a80e312cc067406393560cb425e400593520014283402586221e5a002c9ab000a26a433d89a3098a108425c80250f12247c0208ad5135626944d18025000a19ec4d4800b098a108425c891f0f12010440f8173163a13244d982e306e61d146568bf70ede2f84423885f086228340e681c903960c2467e806d198237746d98d1313322c2415b82ff0346194c43b85a900c634f4182879704460ac43138ba515662eb41f5846080c7266c024817300fa2d8440f40418e12051c0b0823a804b26944d489ab000a268c2188a0d0e1227dc4cc84ef15822a62005c9ab0e1226a4218867b123625040128709135219ec10c800a804b1e243ae832d047a131c20283e113320724087863900ea034439e843a801726ac218899913ee2832002c9ab135210c433d899d134a0014385812500821e241848507098a28344d18421039213bc443810d04de02e4005810915aa05240ab899b11d60c440124041934a26ac00289a908620cb428384c5141a12f44d184210392137c3ea4005935626a4218858f1a7a26ac5c889bb16120b1417a81a313322fdc3b782ed10be26a42188d93198237746d98d13014a268c4d5800512ce25a44cc89a5133a26a4218867b02ba250437886e503be1c040368097133226740ef812512820bec0208b4504be2b1c39b81db12f6018c0e3899b063e01c432a812b0725025e0888096814b360429c8a0d0026054c37c847110d627dc1414097933624644cc878912821dd431c84c904b226c418280211102010c05483930fba071c2cc8929099d02364d489ab086201b44ce81df065a1314506835506b20d440da847b07c5016e4a089ab098a0d541ac840d07a2053c39e4005972226ec58482c505ea068c5fb876f05da217c4d589a9086233046ee8db31a26065465687450ca621dc0028d81065a14e402d84090026054c37c8cb5038633245a88d3d012d016e4d489ab000a0cb421883091b0233045fb876f172226ec176885f16120b1417a81a3032a32b4329874510ee1e2402d8999133a37746d98d1319fa16a409281df011a0fa444184050026054c65a80df1992347c5a8838080fb10c418881f903b201f406c804d122d001600289a90a0d00160ca874519822fdc3b78b9113760bb442f8b09058a0bd40d18cad0ca621dc4ce83f10f12016c525892f174a009c5a58bff01ea2acc0e189190d0e22944518341125224b44d480a5133226ac33d8ddd1b66344c4d18cfd0c4e347c4488005032a1d146568cc1172226ec58482c505ea068c3b78bf7133a0fc43c4805b149624bc5d2802716962ffc07a8ab319fa189c4d182ed10be194c43b81c3133226ac6d981250f3e05cc0098979196a33245a88d3d031d00164cd8b1d0322046413d84050e1a004c5f08637196a33245a88d071a360b5445780cf1656007c002419593320a1a095c1090b220da44e6405b80b626a428340fb99821d144a5405b972226ec58482c505ea068c5fb876f05da217c4ce83f10c0e2e940138b4b17fe) (ReplayFast.packedGroup 6 0x33043a2887681c31bac699842481a734c43a440c3919236a205fca21117102ce5108d9c8157348469b40a99a3e2242052cd1f1a6d028e176885e81330c1c42f4081908e217a039c2ed10b501be183885a80db377441240679bba1072031cddd0b29017e03689aa801b003415f405d82c2067a02dc4c513550106239899e80670af44cd401985be0b1416b4009801226aa005c32b07ba0522004c4391352016c0058019001200cc12189a908622694656832d0ede2fdc0028d3d198201043a28b9113760bb442f8405098a21645f0842105fe01740d18b090ca60b1443b815301d636cc1ae849880bb1cb433d870b0a42063405c869b072901063c488970cf61c2448f87af008210843ba84c9103e26cc4d88881110a0f0430e84490d3d016e4d289a905f6152c12a8062803319ec004872d000a140c4ce87090bfa006402e803313520cb448f87890862131421084b900b6132440f875710ba1d8c3c2830507161e5c156856a80bb26742de86bd0416099435c405b8f1201741b9403f8972015a00cc01913ee283200cc9a505f60014157879680231cb4290818c801310e44cd800904f226a41ee80188013269401f899d089e26a44cd805b062a002400882f1014a049a02dcbe117ee2c7c13482ed0ede217c02d8cad007e2e4415a82f50346194c3a28cc110ee002c4d48db3000a34f45f5817701d500fe48f89a900b6266c0198789007d00664d2899b135209dc1968311046a0bc423b843105fa039c00c405d899226ca02dcb45133500fe33d804102e6053c262403b995a006a019c9a310b226a200ac28516b1002e002800b002a1e343e28244802b002c0378005110e24640228319045a0a8c40984c906d61214110400b8076002c2d68014801701bc002867b0eba246400a89a512821e34019860d0c1e127400581030e5a186c06982511381002e005899b134a005412d83ed10ae26aa019c9a5000a00cc01f806f002a26a4033878d0eba24644a082db05ee25e43dc805b0d7a274412884bf05f22014324868f0d222334452805d00bd016e281872d0cf626ac1fd86b500b5019e4e0801480b70cb45688351105500fe00589a51336005412d83ed10ae26aa01dc00b11c226aa019c015134a09342d64015806601bc0028015045a250400589a50076040c3968503112e11740ef89190eba1e2401f890507be24b449488a50a5212b402f8363023203843868043015e233c2ff80a900ea0b6c324403b80de00ec00587890eba246433d89a91356269403382db12f2096459a8431065a03a4086869500b5019e11a899a8077266c4d282fb046900ce0028099112e140c396806f020619ec0ae8a39045a250401980050132225c4d2867b02ba01bc116894100160bec01d89a505f608d201dc14300e61b840c885bb007602aa019c9190f12028c019878900de1d7448c867b12d2259c4d4800b046a05cc4bc8259166a019c02d4033828601cc0c286e1010216ec01d803281471e243ae8919020608b44a087090b860b8426380a2815708b40c885bb0dc214a4081896912820b0420080750d821aec05585970b361b6c01940ad8b52222a051c1bf0065026633d896912ce269403789a901320b6c17d878914d625e412c80430f46028c02d87090082043c02b4099846a266a039c99b0a06083a037c9a310b226a202fc19104f5002e4ce805f001500ce44b88a50b620dcc3ad8763119a0be40198a470fb5017e4d489ab134610c42c7402f995a026200ac015135500960ee89ea802b005419c89a8802b26ac00a88e1005e266c00a8025135626a41ee8005020625044ce87090b86030c10d838b0c3603b2012c015004a268a01dc99b09da13e43508241041d00ce44b87e0805f26ac4d2802f06220b92017c9a5002a06bc26189a8802b09740028015005e26ac02f899b112e040c3968503128219ec4d289a900761d7417789190f1204440ae8455010200cc4cd872d0cf600142df8275046e2332019c4d50066163428e843d1292251c08a81a9047e1f84189850b0d52107a01dc005005e26ac02f899b112e1cb42818941133a00ec38485c300de1484294815d08aa24940cc81bf00e600142d884dc80e71e2426a405f80be04a40398005031226a44d2805f05de09140ae89190f1200bc3ae89410e12170c26381bf015a010401740ad903e008426a405f80be1e3423b405f805e062402f8005048a057400a899d079224943ae85c30e12250433d84c7037e02b440f84d5099212fc1b98881148222540f18785060602cc34f40ad805e01044ce405f841a2692017c9a305a626ac01789a9134a268c19c803b05de1e2448c82c3000a266c44b872d0cf6128c07780e302ba160c29f870b037a15ba01dc339000a266c44b872d0a0619ec4d2899d0e12170c3e2878d04c6094c1308925007614840ae845503321bfc0ca403b933a24942e18709000a266c396867b0946038c0ae85830a7e14ec2a186ff0742158c3d9822b0cb500be0c489a2802b0974017899b015a1e24017803b13361cb40028503112e19ec00a870b0a4212944b2853b0a7e150c0d586bd07dd00560178005134a057425186e10df6266c44b89a900760bdc396867b13560ce40de801500be0f3410b84d511e20772056c06f0a42057405689a505f6094c2a540ad8f12268c4cd872d0cf6001448c80ad04ea)))) (q (q (ReplayFast.packedGroup 6 0xb8a076ca5d111611fc45b80ec829f2c1c58e814f06e10576395829706d629142e883fa82b71e3c26c40e181c21b4c67e82cb01a5055e17f807282772e8c4cf8b07133a2e44013813a829f2c1c1fc899881fb36ac07e413b968e236c09d41499a26341c68d8a4d06f60fa457e88af0342041209dcb07133204ec5a341438d922d1a09dc17505ba10d40a68180825b266c4cf892f04922e5a082ccc10209044e4cf8adb133503ce29c89a8811b0adc22840818646068a012c8970049002600489aa80771be40a7400980120cb44d440098102002401d899d024a195c39740818076267400481250e5e004c0798cad184202045c889d7163a0ad417a81df03ae068c5ad895305020ca421481131b6634f404680a081e7002401d899d024a03ca094cabf01ef36cc07b4127863e0ba2091cb8f0031044e4d2817d066604ec0d981b511b2146c173830f05fa112a080c201157d03f6561810e814333045598745038626a429c8d811b260282077cd811116207423580ee8143006c04d4081937609a45c789d7163901e609382c4807726a401d8431065a1f02024cdb30dcd00ee01d8d1300122f844d4843118421a040d6865713ee2fdc6608cad0ede02043a2853510ee01e4064832d00920ea40508b09056e0bfc0d18b5b1566070c08989a513ee195c0da81b31a7a364c4d485070a72276467e80dd0152282c52e847f116e03f44d4850719fa0adc21887af036a364c5b88abf149a360468d815d01d20d646838239005e1bfc09a8141058a2e3c1f881df06ea00e4236815b02ca2e9207ecdab013e1b9c6d9813b02fa0f7428d88d90846254c18783ae809300244d289a913ee1e2448f8079065a1a0400381ff036a06cc21887af084201246d9813b11b2074c17381831112055a024c00913ee195c3c48079035a01244d4832d0d02001c3998ba503fe065c5c784310f5e108425c80fd02821d146568c210ede2f845fb80810a6a330443b832303462d6c55981c3007634f46c98539020200244d484310f5e10840ff81b50d02057411f823902461bfc09a837903a607ac24782d90d460dac30d84d0822734a41718811076504066c0809a81fb26ec15a846d163a05cc0b84079934626a442c403b807626a4218832d0f8100ee0948009135210c40248681035a195c4fb80c90a06225c3c4891f007604940ef837514de0cb400383a9109612e40f982670e7627ac4408885089100ee4d2800913ee195c3c48049112e06b42818129019206d40d9868117c226a42188c21171e26ec17f81a316b604b44258849014215a45848ba5058a009c0a0803b1b6604ec0be851b07ba0ce446c830f055a0ddc31481bb0202044c07e807914dd00ee09487610012195c4fb8745035a1dbc5f08bf7010230846568535198221dc55981c3196a00bc05e888b0d0234f44d484311b26050c01d8cfd1282341c25c832d0dde0f9c52e847f116e01b415580630dce36ac5b88a4d1162057406782ad157a1e5c5a3888902e104b65c789a5001206d40d989a90862052409d851b07ba0ce446c8953061e0ab431482e7025905264fb8789025203246d98143001230840d68be113760bfc0d18b5b0ede2fdc04089f7195a14d432b8cc10e8a21dc34081291a7a26a40a481290ec200244d2865713ee1d140d6876f17c22fdc0408c21195a14d4660887713760bfc0d18b5b1566070c67e80dd11161a0469e89a90862364c02489410806115c19683e71612001c162873302822e9401780271a0e1bbc52e847f116e01b415580630dce36ac5b88a4d1162057406782ad157a1e5c5a3877d0ee1052600d805b0282108415a82c5163a2c240b982ce828726a442c41299352268c42c41198e521ce44db410f8d9a027a080c9a9084e1ebc080856a81f3360429c846281d70f3434c40a181921c6405040c98f120d12050c91f0f1213bc0e880a11032264a04fc0670231014e17d897b05d50126029804881371be465a80d1199227145a888b701b203aa04acabd149a033c45840778d7a2c6a024c99b00920a844d44049963e00244cd89d7171e0ad40648c2104d20bd40fc8be106de2d6c07189a9021e216467e85a90862050c29c832d1b0236cc6c98beb198204a44ce884f093e016c506805f17ee04f421084170d0206d43b786f901be05244a981d30306059c4cd81f9009226a4277809b013e10541b686c300ee0e1c04a80f882cf2c2416e8abd196e08c46838167135210c401d8a0c82cf344c06c80a91a3611ac45b806d0556018c3738dab157e20745048b6307ae14aa0a4c9a9133607e409a823900ee05240c7414f8e8a070a01dc9a91a7a27dc01d410f8012266c4eb81f9029e04a40e78681133a074c0f58941021e060c48d878909962d14444881e82bb1f241a8856a829f00244cd812903f2053c0da81d503ca01d4513414f827226a409a833d06b610c403b835081db01b452680ec829305ac0b7837682870c743104137916e03da076cb7101d904a64d1899b134a0bdc26540ef9b0226a46c9853901dd049e32f846c823f018c208411980c60aaa08acd1b02ce2cf2088c2b50cbe0052086cdab1b0a019c0d382ab0d9a018a081c8831416271424a40f780da03b66d580ed055503ae0368a5d01d60aaa077c0bf165903b6373806281d7278c03140e7918202fc072c5391b2102ce6c280b281c7) (q (ReplayFast.packedGroup 6 0x10640f187e9002a13bc58a826e802b26640c186811342065c4d581ad036a06cc01880330036256c06b807f1b6626a43998b1f02ea17041dc8745198230846568b07056e2f840ab853510ee0bfc0d18b5b1346106c00f8015028234f405040bd811a050465a802f017a036c27787610ed604ec55e80cf02e236cc46c83b70262108c23e81f707b20e7c0f581e1045e1a7c1378109084224fc49d83610a160efc5c081e681b726a442c89a281af1c9c39a85cf125e1e2435e873f123224f449c850b03c6079c31988bd0bdd006e4d281831342065c4d581ad036a06cc018899f00fe36cc6568cc118422c1c15b8be105fe068c5ad8ba500f205043a281570a6a21dc4d4801b135226644d0803110b2091200dcd3d003501fe23a89a880672664019899d123e01fc0c1868113422664019899d0e3202e4210805b135101fe43289a310b226a2025c9a1030626ac0d6876f17ee2f8461081970e8a33046568b07059a2662019c9a5032e30844d08183135606b458382b717c20bfc0d18b5b009600cc3c480310e8a330465681570a6a21dc0d981b501a236cc69e80d7078a12c403f8b1f01b6028206bc1970e8a33046108cad160e0adc0c189ab17c2055c29a8877134206b417f81a316b600cc69e81b5036600c402580d11b6605dc09e80a081a30ccc3c483b7026223641d68a5914ee19ac068404b9332060c4d089ab035a00c402586bf02b22c7c4438033032e1d146608c21195a2c1c15b8be102ae14d443b82ff03462d6c0d981b501b6035c35f81590406266a06bcdb31a7a0282068c99f08ea26a2025c0330062012c6d98197184226840c189ab035a2c1c15b8be105fe068c5ad89a308361d146608cad02ae14d443b8681066e05f40bb813d1a7a0282025c183135626840d68031036606d434089a51346106c19b817d133e11d44d44033934200c44cc824510b226a2018c18313421a044cc8031133a1c640198077134621644d44033806226740198999110e060c34080970842016c4d44033830626ac6568197198230844d081ad160e0adc5f082ff03462d6c5598031171e0b140a0802f196a02f43a281570a6a21dc0e18033030626ac018899d036606d44cc89a5040623644cd84f302dd00ce6d98d3d032900c66568197198230844d08183135606b458382b717c20bfc0d18b5b156600c40468141005e32d406c874502ae14d443b81c301a2267c5d18999021a13bc0198db31a261dbc5fb868101ae05d43b58b91004e2d1c55e80cf0e9611fc0cb89a1030626ac0d6876f18422f845fb8175160e1a044cc84ef0ed62e440138b47157a033c6c980f91a7a012a04bc789012d035e4d58cad032e330461089a1030606b458382b717c20bfc0d18b5b156600c40468141005e32d405e80d91332043444380331b661e24689874502ae14d443b81c31352364c42c853919fa341c68d8d3d014203b448c81648063065c61089a1030626ac0d68b07056e2f8417f81a316b626643408031021a035c4d481f909de00cc6d987890e8a330465681570a6a21dc02d861508421dd41378ad5123e004c69e80a081af07e427788870f12246406b861507dd04364d18859135103e65b880f3026d036e3c48183135606b461089a1027a036c0bb40338062060c4d581b3036a080a018ccad032e330461089a1030626ac0d68b07056e2f8417f81a316b62acc019813d196a00bc06c874502ae14d443b81c301a2266c689876f17ee1a044cc89a91b2604346d9811909222e440c78abd019e1d2c23f803101f104660868db3195a065c6608c211342060c4d581ad160e0adc5f082ff03462d6c5598033027a32d401780bd0e8a055c29a8877038634f40ca4031928200c2086c9ab135210c46c98cad032e330461089a1030606b458382b717c20bfc0d18b5b156600cc09e8cb5005e03643a281570a6a21dc0e180d11336344c3b78bf70d02266419c81ab09222e440c78abd019e1d2c23f8d3d0f5e012c2108b71118200c46c08539021900c6443899b0f121cfc5358af104b205343ba84f7030a21bc3f5871f0a6600c443a8118835726ac4d484311346171a0d4c99b0e6613dc2ac850c833f26744cf83f1174a26644cd8971163a2e446108b0717c208ca0b7c789123e266424689a10f661fb40b74199911e133a06dc0db030501762468719123e17cc02e4171911614e468486ef08d622dc03682ab00c61b9c6d58abf103a05c445840db8026247c33089a103062c1c4cc80130282123438c85f30a22036c00a4197934a060c4d589c30ce105ae58f816a832b268c0ca8cff1a0e344c68d82cb0a0e03cc6c880ec82d72c1c4cc8027137205ac5c841959a260b2c505418f960e26644cd8b1d12e20b7204fc6e7013d03f655f80fc831b0b2c40e4183830626aa0adc3f102b5061627485831395060e0c184051351060e19689a8816b26644ce848d0e16221c0bd855f016901fe03f8021125e15120c0c479141905be4cc848d0e3214440b7417d89f61afc51b4169934613bc44384bb0c020aa418c81690ea213020bbc99f160e0adc5d2807917c22faa0adcbe10199026e69e809a816b267424680b5123e056c1b541718a0e33f206dc05d030100de4ce848d0e32036c01b85f882df0dcc274850882d714440c0416785961bba019c999133625c458e8b0717d60444019416592ee) (ReplayFast.packedGroup 6 0x26642058405067e1e24221874112f60c7c2ac8569010e08fc035828d0571000e4d289ab1352000c1968d81160e0adc4cc8033133625c458e802905ea2f841b789a1134613bc67e80110b8210c4258892f0e6601cc0008225141a1f2437f846104aa00ec3e6888d0a2a13f469e8737001a06d437f89a9065a14e46898d93000a04d4011814101be00b44e288b700820aac031804b157e29745058d2707d2087a006ca95025a12d42b48291052a2e22001c9a500062664019899b134200440008737063e04b43c98569052a115a001c9991342268c1b389ab133a250427789a908620004092805f01361a040da81ad12f6016c196835106922c14001803d001a0dfc0af827e813726ac4d484311419021645b807f941601e60208a5d05562afc025806280ef0a941198cb708a501b61de826909e1019e6d68066809336b402440519b5a1b32026cdab00cd012e6d58048808f36144654045996e0d2a020cdb300d900c61a980a8805b16a4054401f86a6222a00ccb4b0e8d005e5a88d08801f0dc4034400d801e003200ac0f1000100460198b1d1332266c4b88b07174a26e44cf89ab135226843b7801117c2005c10e837117ee06b42198a0c802300544d08db3135200644d08015135626944cf89a900020044221824f04aa0e2420d40118066266c4cc8521094612b402a867b00221c2c4d589a5135200044d184ef065a10c4202805b044a017c0da81cd08421bfc4bd89930bae2174018899c8033141c6108b07056e00cc58e8999133625c401482f5174a26e408587470ede2f8400b80f500e600ec00f8d3d133e33046c989a9134633f43b080df1116006458382b700662c744cc899b12e200a417a8ba51372042c3a3876f17c2005c07a80730076007c06f888b184226ac69e899f1982364c4d48367133a2e440cf83f102fe341c377843114ba11fc50681ad17ee03ec4588a4d01f100666c08539138a22dc036843905562fdc031814f0dce2af46d5817f0201005e0148ba51372042c00c899e802b2664019899b13421dbc5838b1d12e200a45d289b90216267c0028c2117c2005c00a81231549005e4d489a11b66216458382b700662c744cc899b12e200a417a8ba51372042c3a3899f000a30845ad80730076007c4d589a5135210c46898d3d1b2600044d18cfd09de037c00b8d13160e0adc0198b1d1332266c4b8802905ea2e944dc810b0e8e267c0028c2116b601cc01d801f19fa037c05489a319821be44d489ab17c210c43b78d3d1b260d9c5c8819f196e05fc06c8a5d08fe28340d68bf7029203e200bcd810a720cb4506805b044a040c08e8421092200b409c82550046267400b8b00807711c40714019819a197c00c40379b26361c6cb8dad034e043a01ac35706a2000c2494033968a0002018c9a302f21274197402f8dd60b2c06940298222023200acc210029007e660803a802f1a040c584ff024100560ad8412800300040c181ad1355000600a89991342005c1228d810002268c3b08cfd13561dbc58382b717ee028c385819703061a046568d3d0052180451e899f174a364c03c82f503f6054c329832901ba16a444589c5116e00bc00a89a1000200a4300801e805f36cc04f8dab157e29743778d07005e01dc0094029832e00544cc89a1002e00044d1817b03061a0401489a3010a1e2418c84ef110e1c2c497839d02d2127440282a902ba05343ab86bb0cd61d9444a8198805300544cc89a1002e09144d485391b2600a46d989a30002065c69e80b50f1236043b0888719fa26ac3b78b07056e2fdc0518183195a267c5d283f100f20bd40fd81530ca60ca406e85a91116271445b809f1b562afc52e86ef1a0e00bc00980a7123e04ac0b540299332060c4d08197000200544d58017134605ec05a801f0f12268c4d2839d02d212741cd82a9029a06d4068401f9342005c4d48001134602d41db89ab066626940c1899f08ca098c13086fe80371e243f5892903c5005e4d48858802b060c4d581ad032e060c4d58001002a26840028041002626646568b07056e02340a9874505ea01cc01a86530652330455981c30d02267c395897f002e360451e801b134613bc38589a9065a0f34137401b887a1d1466085c710b236cc6c8809a802f26a402289a30d0200144cf872b12fe10f42c74015934a060c4d581ad135626640c189a1032e000400a8b07056e001404682f500e61d146608cad03f6194c2308877135210c44d188870e161a046568017000a267c3858681092e0d7421080b909921e2433a85a4802f36cc1968d3d0f5e108405c8097002e004c050401795e2268a00ac9a910b100064d08183135606b401986bd028e00c40cb8745198230846568b07056e2f840ab853510ee0bfc0d18b5b1566070c34089990f1200544ce8b8f091a1c6448f876b07e616f416286170b1201dc28c84e1074205044cf8ba5026617e44d18cff07f626a40c9802f00021d9c06e8d0703fe061c37f8167008e00a4028804d002e13cc47988ef009600dc6d980ee802b26946c989a9006626640c186811342065c4d581ad0062006c4ad80d71b021ccc58f87270e6a17043c486bd0e8a33046108cad160e0adc5f081570a6a21dc17f81a316b62acc0e1876f17ee06cc0da80bd0062065c0c189ab003600cc4d0895b03fe1c9c39a892f0f121a044cc86450c2a))) (q (q (ReplayFast.packedGroup 6 0xa46c08d3d19fa268c6108bf70ede2e8c5f083230a0a2d6c0da81b30d02026429a88770296051417180ad138a011c10180530f7e26a46c9884b0a7222dc689807e80a72c7c1de814107fe2cf43778a5d008a293468d8d131096263a023c9a3028a052c1718cfd0d02266c58e87bf077a26a46c9884b028214e445b8d1307fe019c59e806a805300a442781730406008c58f83bd02820ffc00f8b3d138a010c6898d1b015629740228a4d00e234a41f48069101e1b245848b4714aa0e5a014ccfd134630845d183230a0a2d6c04c853519821d1443b899f125e266c258826b0c8617ec42a83c51352364c015823f1a2610c429c896f005a20840144043925e0e744ad88430781008e6c0899f125e12c4135864310aa0f144d48d93047e344c218896f005a20844e280228083267c49786430bf613240108258806b006c01e8681134a1e24004899f125e0bdc11a82e9000e266c18f81b7096215a43f3821310920a5440483d50daa202a00dc033195a3304610803117ee1dbc0048ba3135600f45f083230a0a2d6c5598681013214d43a28877134a1e244cf801103be07fc399847d0b6a01944cd8b1f025e213c18883bd13b605041ff84d300362694004899f0e66266c18882e88037268c67e8173003e2cf469e8477012600d44d580310012267c399899b046a34f46608033195a00f458f83bd02820ffc3a28cfd167a2e8c3b78bf70132308429a887717c20c8c2828b5b1566134c4d1801f02e62694188884f002207fc2da8a330e4e1cd43408789125e0e743b086ef14ba11fc00d89a30ec233f43ae8941048a364c0418b0907ce01a404a800c8037011452688b1019e2af40348b0909de02742d580b700aa021c0f1801b03361a543f48b150bb500d66898d1b0156297423f8041134605cc48c875d1282091c4bc89a908621b6443d89970c72187c01a4041808a29340388d271a522bf4034887903422c245a387591722032402e8056807b26ac23c8a0c806726ac019803b080a26a201dc32d135100ce4fb89aa806326ac0d68437141900be5b1810703e1007614a821307e900664cf899b0e62044a00bc85313e100464d580110cae026c004899f133a17cc039401180122e8c4ce8b8f13760244190899f0cc2026c02e8b09004e0064037833b18422d6c23886170e2a1c6c2f9820909ea1af405883b9134a3304071892f00e6011c220874501161a044cd8b1f03fe1cd423e8055109e0e1403d86f913560e8c0d681b517ee2f840828b2b00ee005c01d801d0012267c4d2899d0136196404f85f300e60824220847d123e0174021804703fe13d4497808b00aa26ac330899b109e2e3c5d18b090676308458f838513760244190802700322d6c66086f901622f840d68bf7165600ec082806f08e2038c35e80110012267c4d2899d013617cc0398209088211f4023807b1356266c0da897b0d150046656899b109e19840588b09035a2fdc58f8be100ee1d1400b88c501560e8c51e89a91b2600440d6899b0d020ee409f8117096e16cc057808700ea28dc1e683b28023251445a8d81005e1d8400f846b002100be03b8017118a02ac4d18cff007a00cc017847f008100766898311058e00c468d80cb00a612dc0558a37195a2bf421e8d93064a038440e840f0a162dc423f89a319fa23040b9816d04b2007204fc99d123e116204dc009133e26744d289a9135610c43c480a10d0206cc0da809f065a026c4d4832d0862103a04dc9a30f5e108404b84b905b6026a050c9ab135210c4506409f85f625ec2a5409b899219d43cb40858d021bcc3974083934613b44308648810301542588343133501c60388a93149901ce4ce899f087e01cc220407186f601c4457403d934633fc59e803c80f3182c38783f480e707fc060400599fa0704033802d0009019e67e81c107fe33f44d18a0b014a0454171405f9b26344c65682e3149a2dc401b88c7115e033c48a80c507b6020c0d24035935626a4218832d00b6283408e81b5047200d2028c9ab0862016c074835902a101266108b5b17c20202023c99f0e661102005c5391b02141c5f08cfd168e070455e80ad00be271400540239b0207b451e8022803b3604023400f963a266c5a3801d001d011e02380670556018c024805080df0c84037406d80da0c82035ca5d01f9003652e8b71001900f64588167031900ee6608b430079000e660803b0e8a000a02fc46701a9007e00f8a93006101266d380e5018501166c080418166039c02082ab00c6012c02485391b220e0a01ec74509a5003623f800c80670b2c00f400b916e1bbc03c40038512002a000c9a500060004126867080532acc3138a0b08d622dc02082ab00c6012c55f8d3d14b9008e3138084802322dc40e8128801b230407b400b808a189c5058a5d08fe2d0c59e8d1b149a2dc4460804100160aaa002c9c514ba0012005c063009603ca002cabf017e0134025811e80070014001827d000100164d28999006600144d489ab00060ce420289a1134613bc21887af08420004129899b125e0ed40058225152a1f3409f80c7099a08bc4cc80330002094c0d4899b09621ccc4d4851509fa12d436286cb052a0bcc1734005934a26a4001899f0002002a001c9a5000600cc4cd89990022170439989ab000200140da81b312f6110a002c9ab135210c4019899b0002) (ReplayFast.packedGroup 5 0x1c0a5816107721af42e7829312fe254421e80870102184c3268663126a00e437f8079066a139c0754007802226ac4d2800d089e36040048ba30062267c001860b0092330439285f300261be40078745195a0ffc269878918421dbc5fb8099085e038c0da81b303be074c04286030c1200544d18cfd003e2cf469e89c5000e07f40f7820302e6002c0a283b10d7e13b417186ef14ba01145268d1b1a26127400d400b8016268c3018609073a1274587400b9a26019c68d8a5d008a2934504819d005d001e66089ab134a00244cf80030e4a17cc009800f195a0ffc6108ba300621dbc5fb80990022012421780e30df21d1426980151346007c0068d811a7a271467e8b3d0f122f840da81b3172224bc4cd8b1d0eb2009c0048ba3133e000c2f98b91163a1d644cd84b11a7a00544d1800d001e32b43c48c2100621dbc5fb8099002226ac3058049085e038c39281b50366077c23e8013010a051428e82e31352364c318832d1776001c005802b003a15a2013c0250992344c33a80671a36146c52e8045149a01c41f48142803736044d48d930a720cb402d8abf116e10845c4804d0d3208bc155810900c601641db804a802b21644d4400d935600244cf80030c16004404285f303be006c4d18941001a19544d484e500f200e4028400d9a7a33044d589a50012267c00187250be6004c0078cad07fe1d1400d8cfd167a268c3ae8c21174600c43b78bf7013200443058049085e038c37c84d3003e250448c8789036a06cc0ef847d03a62e44042892f004e344c68d806714ba11fc00a81fd03de08d413c820302e60bf44bc82e3149a26a46c98391001900563a28cad17c21dbc5fb8cc113362c7401487e70fda132408d82e30a3a1dd45268d930c6200545b88bbb1612230407f8036805328ec01087b8804f268c4a0839d045a058c1fa401b9352141a007c9ab0012267c00189f70e49000e4d58003065a26a2001c033195a3304610803117ee1dbc0048ba3135600f45f083230a0a2d6c55981b503661a0404c85350e8a21dc3c48011133e006c01a89a319fa037469e8007005226943c4803d0d02006c0038035134626ac0da81b3006600c4004899f125e2464023803513462504019875d12321e2401e86810036001c69e8c21006200245d189ab17c233f40da81b3133e1afc27684b90eea1a645c88013002a2c240138003040609cc45d400397461dbc5fb8099195a14d4660874510ee0c8c2828b5b01ba05140a582e3015a0ffc59e86ef14ba11fc4cd800f0f7e2af46c9884b019e344c4588003149a02ec02f4047808212c425484af133605cc101873b04ae084413840299b02)) (q (ReplayFast.packedGroup 4 0x2c2404684611566037400280231a26005c3df400b963e006c4b389690dca002c48c894112f2096439e82ba8017005401d8d810e8a33046568ba30ede2fdc04c806d0346194c43b83bd19fa268c4cf800b17c2344c4df80f501ba00b44e28a0b14ba01145268d1b167a0ffc4d4840500b6004c21080c9007d006e3a28cc1195a2e8c3b78bf7013201b40d1865310ee0ef44cf872b0cf6181c4978a4b009e145c6c08be1137e03d40058d131352101429c80131b26001200ac99f05c619943f9400b873a11e40c087af084216bc425817d0085001e0078009174600343b78bf70132267c001872b0cf634f44d287890c0e26ac4978cc113362c7400384b1152a0ef40368d131352364c0d1843100160c7c09380210e6e1e5c4d18cfd195a1d14196865310ee10143d7846108422acc06e8097002600646c080230a72001427680148033267c395867b0c0e246403e804112f21cf400ac6e50ee5002e4cd899f0c0e24bc005400f801e0a844d4400f934a00244cf80030e5619ec3c48607135624bc4cd84b1135210c419687af06ba10842d287cd036e00640e285fb042a1f9c3718992801b26ac21b81ad1419002e00c856903220a6c0474007933e24bc4cd86ab074d000e4d589a50012267c0018725036a00c400881df0c1611f404285f3125e) (ReplayFast.packedGroup 3 0x9a1000226a41218009133e000c303892f134a003433d872b000a0ee454586010c8625fc138899b00aa10f40438342800b0024006899f00061cac33d8d3d134a1e2430389ab125e003c0038b45046a062416d89a3001600244d289ab00061e2469e800d001e001c1888b45031208d416d89a3133e1cac33d8607125e00445d184b1095602244d48431065a28343d78be1039a108419180970032068c00980050dca1dd40128855047e01844b7874d02a900163a28cc1195a2e8c3b78bf70132194c43b89a90a7236044cf8607086228341968d9319fa268c395867b0f02))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408400400a000008000000000000004000020008400000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408400400a000008000000000000004000020008400000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408400400a000008000000000000004000020008400000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 82, 87, 101, 122, 183, 205, 207, 218, 230, 235, 242] 0x408400400a000008000000000000004000020008400000810000004000000 hsat ?_ (by rfl)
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
