import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1021fc3783f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xf05d9256)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xb8569236)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x122e3e272)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xde1ac1782b)) (.fork (leaf 0x16a2744a893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x109e0c416)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x124898)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13de74282)) (leaf 0x1de39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2744680d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xfedf625e)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xc8589310)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13e8cc)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de39c578a7)) (leaf 0x11419b)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x114621440)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xe2dbe37a)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14c69128a)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 32 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 25 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 40 4 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 22 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(bitC h 12 1 3 (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x20238460881)) (.fork (leaf 0x13623445883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xf85e925a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xc157b2f4)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12a64d276)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xee1cc33863)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x134838)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xdd5b3364)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x145683286)) (leaf 0x1f63b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1a224446889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x103e00260)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x122894)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x137e6827e)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de3ac738e3)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11ae2e26e)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1298a2)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x1546a128e)) (leaf 0x1f63d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 34 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 42 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 30 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 46 7 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x110a1f)) (.fork (leaf 0x18628c41803) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xf45e1258)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xbd5732e4)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x126645274)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xde19c27847)) (.fork (leaf 0x1aa2744a815) (leaf 0x2b5))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x10ce12266)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xdb5af24a)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x141e7c284)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x12222408809)) (.fork (leaf 0x11018f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1308b0)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x121812)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x134e6227c)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da394668c5)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11762726c)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xe65c5250)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x14fe9828c)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 41 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 37 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 15 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 45 5 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x5702e)) (.fork (leaf 0x15a2744688b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xa611421803) (leaf 0xfbdf025c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xc4d82302)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13d84a)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17a2d44e895)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11161b434)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xe05b924c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xee1cc31853) (leaf 0x148689288)) (leaf 0x1f63ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1a625449883) (leaf 0x1548f8))) (.fork (.fork (leaf 0xb613425843) (leaf 0x106e06262)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x123896)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x13ae6e280)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xb4561234)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11ee36270)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xecdd2254)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x1498e2)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 27 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(inc h 43 4 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 39 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 1 2 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 31 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14622c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xf25dd256)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xba56d236)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x124e42274)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2744c895) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xda14426845) (leaf 0x10ae0e41a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd95ab248)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13f6774ec)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x11620c05803)) (.fork (leaf 0x15e2444788b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x102145) (leaf 0xffdf825e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xca58d240)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x133e6027c)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f63ac5d8ab)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x115623444)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xe45c124e)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x14d693524)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 18 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 11 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 40 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 22 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 37 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 14 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 44 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x87)) (.fork (leaf 0x19626c45883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12e8ac)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xc357f23c)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12c651278)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023f44087d)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x110619430)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0xdf5b724c)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x146685286)) (leaf 0x1f63bc7586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xea1541a815)) (.fork (leaf 0x340580a012223846010) (leaf 0x1538f6))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x105603262)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xd1d9c336)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x140850)) (leaf 0x1ea3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xb255d2b8)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x138840)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xeadce252)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x156ea6290)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 27 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 42 7 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 9 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 16 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023e470881)) (.fork (leaf 0x15226444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x12d82a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xbf57723a)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x128649276)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2bd))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10de14266)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xdc5b1360)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x142e7e284)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16224447889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x102dfe260)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xce595242)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x136e6627e)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63ac6d8cb)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xb615429813) (leaf 0x118e2a26c)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xe75c738c)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x1478de)) (leaf 0x2023c4778b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 29 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 15 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x6a054)) (.fork (leaf 0x19a2744888d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xfcdf23e2)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xc6d8623e)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13065927a)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2ec4e89b)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11361f26a)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x12781e)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x149e8c288)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x15a29416825)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x108e0a264)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xd5da4246)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13be70280)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xb6565234)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1398c2)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xee5d53a8)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x104a07) (leaf 0x15b6af292)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 36 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(inc h 10 6 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 39 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x20220430841) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xf15db256)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xb956b236)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x13a844)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1622bc1882f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15787e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x10a60d418)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xd85a9248)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x10316d) (leaf 0x13ee76282)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xff5f725e)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x120890)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13365f27c)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1622bc568ab)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x114e22442)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe3dc024e)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14ce92522)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 18 5 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 25 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 11 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 53 0 1 (by decide)),(inc h 40 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 22 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 37 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 14 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x85)) (.fork (leaf 0x13623c45883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf95eb25a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11e88c)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x13c8c8)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023c440871)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xde14427847) (leaf 0x10fe18268)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x12689c)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x145e84286)) (leaf 0x1f63b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1a228448889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xa212422809) (leaf 0x131832)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd159b244)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x13866927e)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xb155b2b4)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11be3026e)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe9dcc252)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x1488e0)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 27 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 42 6 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 38 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 30 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023fc70881)) (.fork (leaf 0x15224444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf55e3258)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x11d80a)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13b846)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0xba16c2684b)) (.fork (leaf 0x1ae2644b893) (leaf 0x2b9))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x10d613266)) (leaf 0x10f1cb))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xdbdb035e)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14267d284)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15222414809)) (.fork (leaf 0x12223c46889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1025fd260)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xcd593242)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x13f8ce)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee39c6b8c7)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xb615429843) (leaf 0x117e2826c)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xe6dc6250)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x150e9a28c)) (leaf 0x1de39c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 26 5 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x5d03a)) (.fork (leaf 0x19a2b44688b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xfc5f13e0)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x11f88e)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12f65727a)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3545a895)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x111e1c436)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xe0dba24c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x14968b288)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1422741081d)) (.fork (leaf 0x16625c49883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x10760740c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xd4da2246)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13b66f280)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xb5563234)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x11fe38270)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xeddd4254)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x15a6ad292)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 36 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 43 6 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 24 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(inc h 10 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 1 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14624c41803) (leaf 0x160eba296))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x12c8a8)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xbc5712e0)) (leaf 0x10f1a5)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x125643484)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1aa2d44c895) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1338b6)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x12581a)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x1428d4)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x14620c11803)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1508f0))) (.fork (.fork (leaf 0x105145) (leaf 0x1005f93f0)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xcb58f240)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x13466127c)) (leaf 0x1101df)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f63cc5d8b3)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1368bc)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1288a0)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1468dc)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 3 4 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 22 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 37 6 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x4f01e)) (.fork (leaf 0x13a2444688b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xfb5ef25c)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xc3d802fe)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12d653278)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17a2b44e88d)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x110e1a432)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xdfdb824c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x144858)) (leaf 0x1f63ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x4207c0e81b)) (.fork (leaf 0x13625449883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x105e04406)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xd2d9e33a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x13a66d280)) (leaf 0x1ea394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xb355f2bc)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11de34270)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x12a824)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x157ea8290)) (leaf 0x1f23d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 27 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(prev h 9 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 39 4 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 31 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023c470881)) (.fork (leaf 0x1922a444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xf75e725a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0xc05792f0)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12964b276)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xf61cc2d853)) (.fork (leaf 0x13225c4a889) (leaf 0x63e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10e615266)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0xdcdb2362)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x143856)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xda1341680d)) (.fork (leaf 0x14224446889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x104147) (leaf 0x1035ff260)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xcf597242)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x13766727e)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c6a8d3)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xe615429843) (leaf 0x1378be)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xe7dc838e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x15369f28e)) (leaf 0x2023c4688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(prev h 4 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(finish h)⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 26 7 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 46 5 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2b44e88d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12f8ae)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xc758730c)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x13165b27a)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3945a8a5)) (leaf 0x3343684f09c1362484501a)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x113e2043e)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xe25bd24e)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1458da)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2644a893) (leaf 0x15687c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x10960b414)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xd65a5348)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x141852)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x11b806)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x121e3c272)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x12b826)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15d6b3294)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 22 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 36 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 77 [78, 79, 73, 69, 109, 13] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 10 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 32 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023e4748b9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xf0dda256)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xb8d6a236)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x12363f272)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1622b41882d)) (.fork (leaf 0x1aa2744a893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x10a60d264)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xd7da8248)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x13e675282)) (leaf 0x1ee39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x640a813024043084)) (.fork (leaf 0x19a2b44680d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xfedf63ea)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x120810)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x132e5e27c)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ee39c5b8a7)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x114e2226a)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xe35bf24e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14ce9228a)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 32 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 11 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 40 5 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 22 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x5)) (.fork (leaf 0x19623445883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xf8dea25a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x11e80c)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13c848)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xf61cc35863)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1348b8)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x12681c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x108a0f) (leaf 0x145683504)) (leaf 0x1f63b4758cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xde13c1780f)) (.fork (leaf 0x16228448889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xa212423809) (leaf 0x103e003fe)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd0d9a244)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x137e684ce)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xb0d5a2b2)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11b62f26e)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe95cb252)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x106a0b) (leaf 0x148860)) (leaf 0x1ee3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 42 5 (by decide))⟩,(up h 117 [118, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 9 3 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 38 6 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023fc7d8df)) (.fork (leaf 0x13224444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf4de2258)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xbdd742e6)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x126e46274)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2644b893) (leaf 0x2b7))) (.fork (.fork (leaf 0xda17426845) (leaf 0x10ce12422)) (leaf 0x394368670cc1963084504a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xdbdb024a)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x141e7c4f6)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1322240c809)) (.fork (leaf 0x11318f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x101dfc260)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x121892)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x134e624c2)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3946a8c5)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11762744c)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xe65c5388)) (leaf 0x1722dc59897)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x15069928c)) (leaf 0x1fe3bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 26 4 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 15 4 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 45 6 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x5b036)) (.fork (leaf 0x19a2744688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xfbdf03de)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x11f80e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13d8ca)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3544e895)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x111e1c268)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xe05b9370)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x148e8a288)) (leaf 0x1f63ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xbe16c0f81b)) (.fork (leaf 0x13625c49883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x107607262)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xd45a1246)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13ae6e4da)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xb4d62234)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11f637270)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xed5d3254)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x159eac292)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 43 5 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(inc h 10 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 39 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 1 3 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x18622c41803) (leaf 0x14b866))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x12c828)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xbbd702de)) (leaf 0x3482d0560a814a28842024)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x125643274)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1722d41c835)) (.fork (leaf 0x1aa2744c895) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x133836)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd9dac248)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x142854)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x12620c09803)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x150870))) (.fork (.fork (leaf 0x103145) (leaf 0xffdf83ee)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xcad8e240)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x133e604be)) (leaf 0x3bc3f8700df1b43384f05e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x17e2ec5b8b3)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xc214427811) (leaf 0x13683c)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x128820)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x14685c)) (leaf 0x1e23bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 3 3 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 11 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 22 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 37 5 (by decide))⟩,(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x4e01c)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xfadee25c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xc357f2fc)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12ce52278)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023fc4087f)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x110e1a268)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xdf5b736c)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x146685508)) (leaf 0x1de3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x12e25449883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x105e04262)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xd259d338)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1408d0)) (leaf 0x1d2394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xb2d5e2ba)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1388c0)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xeb5cf252)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x1576a7290)) (leaf 0x1ea3cc72875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 27 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 42 7 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(prev h 9 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023e460881)) (.fork (leaf 0x19226444809) (leaf 0x14c868))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x12d8aa)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0xbfd782ee)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x128e4a276)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xba16c2a853)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x2bf))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10de14426)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0xdcdb224a)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x142e7e4fa)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xba1340e80d)) (.fork (leaf 0x1a224447889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x101147) (leaf 0x102dfe3fa)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xced96242)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x136e664ca)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1b235c6a8d3)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13783e)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xe7dc8250)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x152e9e28e)) (leaf 0x2023c4748b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 26 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 15 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 46 4 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x79072)) (.fork (leaf 0x19a2b44888d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12f82e)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xc758723e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x130e5a27a)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da394568a5)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x113e2026a)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12789e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x149e8c516)) (leaf 0x1da3ac728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x7e0dc17827)) (.fork (leaf 0x13a2644a893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x10960b264)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd5da4346)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x13be704de)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xb6d66234)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12163b272)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xeedd63aa)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x14a864)) (leaf 0x1ee39c6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 6 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 36 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 43 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 10 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 39 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 32 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x12622c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xf1ddc256)) (leaf 0x1101b9))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xb9d6c236)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13a8c4)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xea1cc1a833)) (.fork (leaf 0x1aa25449815) (leaf 0x1578fe))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10ae0e264)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd8daa248)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x10616d) (leaf 0x13f677282)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f18d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xff5f73ec)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xc9d8c240)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13365f4bc)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17a2ec568ab)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11562326a)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xe3dc037e)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14d69328a)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 11 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 40 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 22 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 37 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 14 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x7)) (.fork (leaf 0x19623c45883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x10ca17) (leaf 0x12e82c)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xc2d7e23c)) (leaf 0x1101a7)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12be50278)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023e440879)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x110619268)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xdedb624c)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x145e84506)) (leaf 0x1f63bc758cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x13a2540e815)) (.fork (leaf 0x1a22c448889) (leaf 0x153876))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1318b2)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd1d9c244)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1386694d0)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xb1d5c2b6)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x11c63126e)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xea5cd252)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x1566a5290)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 5 3 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 35 3 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 27 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(prev h 42 6 (by decide))⟩,(up h 117 [119, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 38 7 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 30 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023fc60881)) (.fork (leaf 0x19224444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xf5de4258)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x11d88a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13b8c6)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x2bb))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10d613424)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xdc5b124a)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x14267d4f8)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19222424809)) (.fork (leaf 0x14224447889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1025fd3f8)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xcdd94242)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x13666527e)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3ac668cb)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11862926c)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe6dc638a)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x14785e)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 15 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 46 0 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x6604c)) (.fork (leaf 0x15a2744888d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xfcdf225c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xc658523e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12fe5827a)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ee35c5b897)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13583a)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xe0dba372)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x14968b514)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x7a0d416825)) (.fork (leaf 0x1a62cc49883) (leaf 0x15587a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1328b4)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xd55a3246)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13b66f4dc)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xb5d64234)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x139842)) (leaf 0x1be35c63897))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xee5d5254)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x102a03) (leaf 0x15aeae292)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(inc h 10 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 1 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x18624c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xf3de0258)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xbcd722e2)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x125e44274)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44e895) (leaf 0x2b3))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x10c611266)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12589a)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x14167b284)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x18620c21803)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x10c145) (leaf 0x130830)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xcbd9031e)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1346614c0)) (leaf 0x2023846f8d1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba354668c5)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0xe214427811) (leaf 0x116e2626c)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xe5dc4250)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x14f69728c)) (leaf 0x1de3ac738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 26 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 41 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(pinD h 23 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 37 6 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 15 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 45 4 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x5602c)) (.fork (leaf 0x19a2444688b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xfb5ef3dc)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xc4581300)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12de54278)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3344e88d)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xde17c27847) (leaf 0x11161b268)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xdfdb836e)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x1448d8)) (leaf 0x1f63ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xba16c0e81b)) (.fork (leaf 0x16625449883) (leaf 0x154878))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x106605262)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x123816)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x13a66d4d8)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x11a804)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x11e635270)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x12a8a4)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x149862)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 27 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 39 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 31 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023c460881)) (.fork (leaf 0x11e23445883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf7de825a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xc0d7a2f2)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x129e4c276)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x20238440861)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10e615428)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xdd5b324a)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x144e82286)) (leaf 0x1de3b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16224446889) (leaf 0x152874))) (.fork (.fork (leaf 0x107147) (leaf 0x1035ff3fc)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x122814)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xee19c23827) (leaf 0x1376674cc)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d239c728e3)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xe615429813) (leaf 0x11a62d26e)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x129822)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x153ea028e)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 4 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 34 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 26 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 42 4 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(prev h 38 5 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 30 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 46 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2744680d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xfe5f525e)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xc7d8830e)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13e84c)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x17e2dc578a7)) (leaf 0x10f19b)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11462126a)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xe2dbe24e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14be9028a)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x620bc1682b)) (.fork (leaf 0x1aa2644a893) (leaf 0x1568fc))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x109e0c264)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x124818)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1418d2)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xb7d68236)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x12263d272)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x12b8a6)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x15deb4294)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 22 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(bitC h 12 1 1 (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 44 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 32 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23042c2449f81da03bc1bc449d8d8a1b241b0449190721b9c16186ea85ab0b6416a835688fb323464e4415882a2c0a23bc415160111d620a8afe88e7105457e4471882a2bea1d5c3ab142d11be1d58a1488db0eac509446b87562842233c3ab141d0f961f28a0888cb0f94503446387ca2812230c3e51405117e1f28a0087d30fa44f5445d87d227a222dc3e913cd11661f489e488af0fa44f144558016276a227c409131111362048986889710244c244478812260a222c3eb12cd0ffe1ff895688530ffc4aa440188022522205c401128d0f9e49c840b07ce24aa213c40b124d1096412850a884720a422644219052112a12cc82704b1091e41182468237208c08d4093904e024a20fc5150b11107632d87970ee9106e32d87970d01026604c83568833038c4164417962a19ac58b441595ee000457c44138bd617b42f785f106f6104635c86bd108d103e0bd8830880b1f3c02d883087f720bc2b888ad0add0fde4af8961010f1244043883887d3277c1c089e087cb27f44ff81338a4220c4099852310650f564f6887913dd0eae505839114190ea625c883481bb27344e589a310ea2692005c00b13762722005c40f01ba10244c5840712fa10144b683ff12ba0f541d583e507d20fdc1d4800b19363264476400b801623ea1d4c3a912110fde1fb891287d30fa449043e587ca24c21d5c3ab12810f561fd894e81bb102420383eb07fe10044cf89a1131a263c4c4897912f625bc4b48957129203741f383d5125224ac49289190366245a06ec93912660374416440f8812101c1f589b5136e268c4d2840d133626244bd896712be219c4b0440d934a268c4c68871131d102e205891506fa245a205c3d5123110264bf838b1301101e1f5840512d50fae203840907d60f9c1ea893b127a24d4494892b124a24640d48916881310044a5440787fe2562202c40508020fec4a6440587fe256a200c943000625121ffc95106fe254a1fdc3ab07d624fa1d5c3e5075624ba1f2c3e907ca247a1f4c3f707d224421fbc3f707f6326464b88ea87f7002c47c43f78752241a1f5c3ab07ce24b21d5c3e5075624721f2c3e907ca243a1f4c3e907d6325c64a88e887d7002c47b43e9875224121f3c3ab07aa246a1d5c3e5075624321f2c3e507ce325464988e687cf002c47a43e58752240a1eac3ab12160f541f28c91191e238a1f2c00b11e10f561d488fe87570eac1ea8c93192223921eac00b11e50eae48083a9904e23f2005c82311dd002600488ab00150e9e00488a900150e9600488a700150e6e00488a500150e66004889f0015001e004888f001500160028857000d0e460028855000d0e2e0028853000d000e0028851000d0006000884f00050e06000884d00050dfe000884b00050df6000884900050dee414882510850de6413882310810d864128829107d0d5e411882710790d46005882100110d3e005881f00110d36005881d00110cfe005881b00110cf6005881900110cd6005881700110cc6005881500110cae401800a864b200400543238fba002a190c7db00150c6e3ec800a862f1d3c00543038cfe001a16ec67d000d0b1e33d8006858b19e400342c38cee001a160c675000d0afe3398006855f19c400342a78cde001a152c66d000d0a863278002853f1934001429d8c96000a14dc64500150a66320800a852f18fc00542958a72001a149c537000d0a4629a8006851f14cc003428d8a62001a145c52f000d0a262968006850f14ac00342758a52001a139c4f5000509c6279800284df13c4001426d89de000a135c4af000d09a6256800684cf12ac00342658952001a131c4a7000d0986252800684b7128c00342498942001a122c49f000d08fe24e8006847b11dc001423788ea000a11ac473000508ce2388002846311bc001422f88da000a115c46b000508a6233800684331194003420788c6001a101c461000d07fe22f800683fb117400341f988b6001a0fbc459000d07a622b80068373115400341b7884e000a0dac425000506ce21080028353107c0014197800e10740024179800e106c002416d800e1064002416b800e105c0024169800e10540024159800e104c00241458006104400041438006103c000414180061034000413f8006102c000413d80061024000413b8006101c00041398802002209bc3fb001104d61d48008824f0e9c0044111874a0022086c2670009042e13280048213098c002410784c20012082c2370001040e1198000820308c400040bf845e0002054c1430009029e09f8004814b04f400240a382760012050c1390009027e09b8004813b04d4002409b821a000204cc10b0001025e08480008113041c0004077820a0002038c0a9000901be052800480db028c002406b81420012034c09f0009019e04d800480cb02640024063812e0012030c06f0001017e0368000809301ac000404780d20002021c067000901060328004807f018c002403b80c2001201cc05f000900ce0198000806300c4000402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x116e355883681c3038441640df81be20b21dfc3bf1075112e1bf84788807186441a40098012100a221c7c307a61dc2022c045106e110c417440188b6112c4ea89d7139a272c06e87c70896275406e89d7137626fc4d48401131a0ea44c747c7905603d44dc89bf135210044c680b7131d112e4dd844a80572eb40158bae82bf057c417427984f20a041ab47b9817602e41ab47a39056188424784b88f3b0ca4394830a8f0720c40a9812b081d1c6e527859714a10396072882c883f20c42c7841e8e2f1c5c38d88468e931d2449b444b8896270a396c72d18c91dce3968c6287ef0fdc4b147198e3225ca373c8390cbe1cf437345838b0620c2354c6a9106d1bbe41c8329106e197c377476798821f44621417b86fe0b640bd45f3954217cc551474f975a1c345d745f7954217dc55146398b4606641bd800506f1177656e822515b5157e5578ab115422a8c54a888d151915662ee88328a9b0c1c43783108a8f08943198831105a0e7402d840e8a5704bc09688330c6620c2284c7090e0a211a261c6c70d9612be257883a862b0c54197831088ab0e540a58372889b1a2c222c4350d4d10ae2a3854d06c1089641a882d044a18e4418440d866620b2204c52b1075101e418851f0b010fae08c85ae87d320dc0fe82190d490bde17b870d10710f962ae855f06c10f561be842a875715642a8836082330464284882e81b320cc28b85ed0bc102f65b482d316d5002e1ea874f07560f941ff89fb07d21134222800b07d6101c20489db13ba103406c898f131a27344e5895f12c202f4261882a81b3259c4bd8455131a272c4b780d9105911564c48977130e26744d889bb13891116222899708aa03744d6444d88aa037422689b1138e002c4ee474f8ac228921eaca39146e1d3c51383d514511d3e1ff89f708ca11bc22ec56114450ffe22e874f0896271c1ff844d13651d3e4ec844b1376270a225c3ff135e26b4206840187ce264a1ffc3e7088a26621f3c44b0e9e1d9c1ff84010e920f9a3b3c3f712c91d3e38c89748e9320b4499805d12691d1e574800715d51d06591800516491cfe598827f16650cde4168bd7066e2f6239cc83718721f1461b472d98c20f4c62f472598fa0e9c63f444f990a0024643444d888a26742278719080e25e2222c44d0e4a0fdc22247258e3225da1fbc95f07ee20ac04289608ac3286441a85611435077e0ef88328e3b20cc28f86330bc9013e418818b009e1302105caa104162a8a38cc96f012225c2388c9cb139a05fe27584e506f505ee03e8072813f20c40bd809f02fd1c0632e86ee8dcb10dc2b945878a2a161a369c7390e66211a2e8c4890ba11b3e3de87b48d9b1eec3da46a389960d82349c8310b0a1a4c114837a8d3b1dd446987768d2b1b9441c469390621604143858483cf079c41943c3878620ea341c75b0eba0d822b6c56d105d19fe02b82b087a71fac1e9883a89b7136c415467d90d2070a33dc82f029620bc08b818702c919e60f68117038906860d080728cef0d2c1a483568ceb0adc15d8861105919ce35b86c106f519c641c86eb11a61bb2337c6e7107119b60f681e48143077c0f180a10ccb07bc1bc466389ce13a442344e18f321e543c9879706f6138427188468c9f306c3cd8c1c8c9b1c6438e837a8c9720e41bd847f094e1bb2324c59f108d16be0df8865038516062c0883081d303a41bd8005093d07ee55081fb154516ae24184d48b4f16ac2d388468b5316a42d788468c0320c429a839509ea0ac40bd8109013e0de201dc68306c100ae38a871106f5009e43d8180804b00ec01280270056180407346458ec61d841b0464394aa29aa320caa103e62a8a31fc093107118ae32c837a81cf039c4164607906a14fc30c46058dde20e2301c23104de0d82300c3331059179e38188b70e01176633483608b8b20ac133826309a515e627f84f68aef20bc2bb85790ad91656625839b189913f6074882c805700ac0138025007613f407145658c4620d22b1c37b0cb21bba071c82d10d6038a2a4c8cd0fc9024e185889b060d00ae04884fd007e007400c802b004a00440068092812302444164539970e2e62297cbe307322f921d1cc6b0a5d024e1d180928a6f203c18344dd8bce20ca1d1c4dd012a097e1d1825e8a6b0e5415a45338da61b5c1834531854a0b143c544f189e231d2297c4f118e514b63ca8793108d14ae1e3888707790b1641b82c505ba1a92152c837054a0a9c3524529905e188c2a58527905e15b4146856a85870994161837a8a4b140c1bd452387a2068c1e142c3906e0b0c16386a48a4316dc27b450b87a20f0a27ec333105913be3fc84ee8587099416144f590620e5426044f38ada16442ca884689e331bc1d28c7089df147c2ee44d98e5e13620c1c1831061137615c849b04b319ac12c44d98e761d1441c82d706110b0e161837a84d309a4181837a83eb2a840fa8aa28923124441c429f853e0d8224dc2b911220ad2048c091093620ca266c82f0c46152c26644d1878220ea267c8330936024a266c82f087a1efc2b544cb9062146c2c044c58e02235437f44c182fe20c225cc4d9105512c61a084af87be0ef2256c7470e92211a1f0c3e10ffe20ca253c707094d12ae17082e306ad12a63fa86670f3a1e1a248c4910dd6129e385837a894b137441544a3811e077a250c8310b16)) (q (ReplayFast.packedGroup 6 0x179244dc8370f76225632f82038c32080c357456390721244253848d0ac51966253837b0cb21bb2449c7bb0ea62132448c3d1077d223e41c865f0fe619ba445c837087a1f0c30c487d87120dca43dc21904061f42426c849109921e641c87f30dcd21d630f860690e302cc05a835683c7078443d81e290df0d842a783d490d3145c2f248678356069c141485d88660f522a7c5530a9e0d8242dc14f06ad215e41584e1109210dc0b14855886a0f52429c11510a304b43e3484f822a051c3e345458a8a15e2426c7790eee196c282837a90971d5c3ac836090931e5c3cc837a810f021c41540279062009c2604843806e02d40a48034908320ec1e885230786170c41945238a4620ea408c12b0f8d057e1a3834506ad05760ae887f02bd1cc60c3818b06f10cb6196873d10710a0e141828506ad0a863988836853b0a7415087848d6f1adc41b47d997fa3032239cbf3179e11ca3ebcbb1177d1d365c78ba28e972e3c5cf474996da2e023a3cb4516b11cfe5a28b5e885310a439f45dd8bba1cfa3a0caa715751ce65538ac08e5b1584548472594f62a4238cca7b152d14862908a6a88af115c52346ef945a291a238c457148111865168a40882f105c3a38b6e882f105c3a08b5a882f105c214846108e22c3220bc417168d10a637284290fb22b4a372c68d0e922af2346c6390e722aa231cc5610e4a2a4a2b0c5610e3229f22b0c5210dde29b2290c4670ac2295a233c45708ce290a22bc45f08ae28ba232c33b0e95114e2ce81950c7111462a787590702146c280852087f31f5c22943e390221d32113c81108a10476113811c849b0f8c126425d87f209720cec3f903390f9e1f3846488170f9c4df840b0dca274a22fc3e708be1a344e045958b2a1cb23edc7db0e5920fe60c8c28907b305c61448299832309a413cc17184d20965fc8c0890432fe4603481f978e11da40ecbab1775206e5d48bba90332eac5dc481797522ee240acb871735204e5c48b98900b2d945bc480396ce2dea400c46d16a1105656384148fff2b2420a47fd953e2aca3faca9d15651fae54f8ab48fcb29cc54347df94ea2a22005c00b14c511be0058a6088cb26fc22f43e788ca0f9c4ca4465932226aa227cc77089d117663b8c7a87ff0ffc525442787fe2922005c3ff00162932200c42714610ffe3ef845d08de119420083ff13f11f7e2138a348fbb109c519444f98f2113a278cc6d09e11cb662d872c8ee7315c3b94595986a16523edcc330b2919f6618867c8a5f30bc33e447797aa11da23acbd308e90cde5e8852f066e2f72297c52f17d11d1e5ab8741882e2d0a236cb1308d911ae588846a88c72c3c231473f9616118220bc4710e7e1d04584841716311d063a08b268e7f1cfc59a441595b2105222ccad708b1111e56a84468bbb2b4421444718fb211c43a38acf0bba2b7a3a3c74715d91f6655c8749954a1ce6547872594f21c6653486ef94a6158651f846788ae28aa22fc9d10815115e372856108ce117c4f889cf08ad15862b08a1c8dcb26f4346c991134d0fde49283f688fb248c1fb444f88fa113c3928c82889f113c645447d88fa1a343928c808d1b113c64445958b2a312439c8c3e8b2b1654629467d8cfa311c39c8c3c8cfb1654628447788ee0cdc5f044778a5e2fb223ac475066e2f7a23ac52f17d511ce239833717b511ce2978be688db11b42398417164111ce3a08b2e88db1cfc59e446b88d611b420b8b1e88db1d04596446b8e7e2cea231c46308d6105c58e446b8e822caa231c73f167111862308463082e2c6a231c7411651118639f8b36882b105423085dd15cd11863a38af488b311dc22c85dd15c911663a38af2888f11d422385dd15c5111e3a38af0885311cc21485dd15c110a63a38aee884f109c236840113ea118a213c5611441102e205846b08c211644f9440b8ac2287a1fbc4470e320fdc214840b084e1d2221fc43f008a20aa19dc33b105903a64168091092e03a2324c7090e0a1924253466d8d0e1a3419983068143028441941a186fe023c0d0410f8702054c095810e88ff0c7c377447986fe11fc23c448786fe121c23c45879062163c2c3407386fe01e40394663905e164c37240ad86fe02b404780728c7707b408b867d0cf115e61c085788b5720cc092866c89c31e4c3ca866309c1135e41584b30b5512c6112863a8837001420d43c5896220ea0b1c82b09ae22cc2524161905e058443b8162878320ec1e2889d0781038e07180e681570e2c05545858b0a20c22c5c58b10611f561e2883a877b0ef441d43c7878e20ea2f2c5e5106517862f088328bc7178c41945df8bbe20ca323c0070c8d16262c488308ae715cc4174651800219421cdc39b0fbd1a061d2880487fb001434043a7874e0ff226ac4d51055134e269882a8fa3135c41546ed8dda20e2374c6e9107108e600082388dd71bac41c4469800611a23a8c3990ea11abe35788368d5b1ab441b47c78702043a178c2f1107114ee1c8853a8d570dfc03940d781ae20aa068c0d11055034e069882a81ab0354415403586fa00d20c0c181106105f60be883082cf059c417415d82ba20ba353c163105d05960b2882e89ef0e0427b41e183c220ca0f1c1e3106508b6003822c83cb0794419456f8ade20ba2b4c569105d15c62b8882e8d4b1a9441b456b8ad620ba30cc6a7106d) (q (ReplayFast.packedGroup 6 0x2666247865f0fe61bc24cbc65f106d26565e1847493270b041bd49918a0213da4c5c7970cce1e224c4c2bf06f5261e09f86c50cd219424c2c05701cd260e333890306f50f5621683d492d312144b4431386660c4a4c0c7650cee10ac36743a9887e15aa05bc0b7075220aa4bfc65f1115217e41680e510be039a4a8c32d104116a60578149006d13f623389530c86247c51d42fb85f61d3c41c4067905a039443084fc80c7018c03381c0848f198412343379766078e4a88bc1066d03e601080191066199404681e280e3293c2d48a5080df03e4416406d80da01c40e0406980d201bc0e048ad905612e445684da924f164c493497d8b7e16f41b042fb975a0bec5d7497b939a272c07c882c92f32e9447cc8f908e925de5b482d116d5194634186570ca11f5e0fb837a859b0b34168884488e71f5c239497596d61a6c41b403b8d1200ea4b9c0f509ca20aa45fc5e3117e1782035c1bd00d6070a4b8c833151617cc477ca951555117e41589a508bd07ee4a788ee83eb07ec0fa88448ccb07b4332496f8a061dc24b6c8310b1e25ae28985888dab20ec1ef81a3078113be27788328da31b4436a836092d31b5424c844a8bff14ac2a345f795422a8c2fb85ff108d157e558855f15162a524b3c8490f1925961f3890f06f5258e5e18c1308ea25864a78c0292bf0e54207495d89160dea4adc115105d21b606f886d01c121460a988509183165c25046618cc220da300c05b0a69014e3c788c10f11010e41886011062014c1ca82b5008613d249ec05101c5021e310848f09a902160428086925b044c0f685ae90d7014407341e58cd219420f0c83303ca21ac0f0492580b620b2474c115042206f2300c05b0c010b3e1678844903f087c20740658832019406f41998d5e080c0cc42c7906e197c3dd86af11360666163837a832b293c528819503320de2052c1bd014a0702079c0f101e62112091c11302461f1a22fc0dd08be24cc4dc42d585aa23ca3eec0b110560ea420145218e6e1d0c423447d907224b4374447188fa28ec4158925134a11c441886430b3a1482200c47d147a20c44178a29123e10045228a588ecf1d9c474432d865a207a239c93d065a11ca19bc32d066d1a3623e87dc8bbb24142ee4463920a118a1fbc47d07ee1a34560446b920a11aa400c9051001109e23e842692b311f4200445787ee11f422b43ff88fa0ffa214c3f7120a11f4214472d88fa0fdc396463988fa0fdc31c441787ee11f448284171701255e1fb847d08e11b9623e83f70dc925561fb847d0d1a2aea4a9c47d07ee1482233c47d07ee119a22fc47d07ee117a06ec47d07ee03722b0c47d07ee158454b47e580161f923efc00b0fbd1f6e3b387da8b2b1d9c2ca467d8ece19f2297c7670a5d209649e8824904324f44104475865a11d223bc32d179211da4a8c93d17e9253e49e8bf6919f12cc25a8360825f04bc3e348bb82620792331c641155d0a764178663086e164c45d41b78b7a16fc41886330a3e0a741b0854f036e101a375c6e9119e1baa2b9c82f0ae622ee45d856c910305f44408182929b2a841048aa29297125c37e49498232141c0e2486587ee11f423386430a421c6c51e40d58106021433740d39056034c43280d483df01fc0f781c4928f2d545bb894596ba250e59f8b4886432dcc59f874686370c6c190878c92830c442a0827710e124e61f9883b101a20d2237c1150389002e23e846f128228ec49f893900152506213800a927f247c513493d97de1d945f8447d93da04644f743f7906e0fdc492882b088211f2482c905106d0cb65e68bcb12760cb441b493b8e8a20aa49cc40107fd196632c8838926f0e3c1b949358ce6126a2cec71b1451013641885130b3a1622012c04d004a00d2499c9cd01ea272a15fc2bf0f1924c611781b306c123c64788830918b2314419492f80ae00de01b8034916322c43e8492d91661812025c025009600d2160c6a905821862495c255047124a616382a70df91d163a28836857f0afc3c2408b85920de203ac08b00e9249e2c7837a8817303c60f4193949e064c52843e7954217e455140dd87ce0374205492588fa01141fb492396922d72490ca4f0b4a294248fca4f031e2942324c6490ea2211a48ec8310a2a1e34149858892372ffc6074903920620c248cc45d089d240641884070a3e24022d1ca4f0b46294248bca7714fd245641888330a26162414884dc922720c441985130bca0a442c4491184920dea487caa10bfa2a8a326cbad0c9a2eba144c5e305121562486c60504ca19ba485c65f0f76229a484c27d04ee0d5a483ca4f0b3a2942482cb050cc22c1a196cbcb065a2f32481c51f0f9e101c480c1f70b1123f62f588fc90d320cc2f6886891ff13dc1b048fd8be2211a47dcba5176901d603a86aa91f32ed45e1469382d605640fc869291ef0ccc41648f580b2210a12bc257047123ce18f830891e31f3c20348ef980623b66098c2291d70ccc2a642f785ee0de2474c7db0a5e13c43b9845d0746113a44bc5ef06f515061868897061114f629e854106c1239e53f8a9491c720dc21d88e291cb1efc35448e38f7e237635488cf08b523162f784970bc522ae415883708721aa443d82191162136a454c4810895229e3b8828f0ef1229621d86a9045215b2217c42f07a9227e41985130bda1792145c2950516) (ReplayFast.packedGroup 6 0x22cc05b8217130e285c248883704e71eec32f827313de23741ea844906c128c64b6835687ab0f941ea836092db04543e3435d90760d641ae8409022a12aa1aec83b06ba0d643e3896c945f06941b38369106e1cec32f88910cdd161651784db037207fc2c24a2f83d2081c2c2496d89561022448c83b05ae2242026c04d12da0592516c38b06f5287e28e8578941716841cd4a01943e0d824ecc67d0b2a1dcc27883a3123126366058c0f13b1198e3b983a288bf198c50042db931a117a0fdc2db141607ea1e6ca0b079913f6331898d09f9105616d8a0b082911c64c6866308e12196331898d10c91d9e50587668e930b6c3a443f7931a198c1fb481585b6205229cc2db0a71115e4c684568853198c4c684288e5b2634331872c8c732634331863892af26344ab46e5931a198c3724955931a198c4aa4953931a198c4a94467931a119a06ec98d01b9190e33186428ac3198c4c685608fcb198c3f2400b8cc6002c5398a8889e3282c27843a394160e8a515c2db170528963318a709447198c5374a2185b62e12447c73b111d1ece3d98402943f191428e8784943b10e4219837b0c8a0afa50dc381095522261b3836506d60db41b4821708aa24dc418851f0ea623521e3c83b078e22241df4873905a0ccc18340f581ea0ccc05880e286230c2443983109433145414a88d4942f14543cc88d4912f17b444b40f7811a0382072c21b01ee0392090c1210f8d28563dc8306882f198c16d898d16aa105a39cc663131a29dc31c873907ee284e3208a8a84e709bc139877094232ab453b8724941f1ce42234a0d87a6197c3bc4a0b98ce1fec63442db96fa0b6c5be86cb16fd0b6e41c82db16fd1f7e3318a710fbd157e54d855e9413203441d455b897222bc2524219816e23dc0494209906e0fa410c88d70d590816104820506f105362ad814d1061198e53281a514cd170e4198a8d1532198a0d2c8350b86069441946b796d21adc5b54a0792c2304a502c7970ef1216e0a8885a94071d042ee4053854e0b740294a01931a1c6c417819512f613f2181ca770c8229fc47742af855e0c0c02949ff866602c4185430f866602c418749fd931a20b44dd893308cd27ee172830693f30e5413d82b093d31cbc3a28310931f27a44c6c98d016e263a3b7ca81152a1dba4fbc47516c127d641c873b091e1a524f9c66700a605e40b5884893e303cc071430d863e02c418649ef8d0a1a2c1b049ed8f761de24f5c5b70b720d824f4c9bb01b9236646c87b48d431f3c3a987b48d3f1a7c35084d493cf157427b48d58f1623543c649e584c619c24f1c15302aa12aa197c32f06320c2a4d9c151029e12aa412c83b06821b5222cc44715562afa223c825088d105641287eb1536105455788011586201422c853908ea205c5b0895116ea209c5c289b30ecd177641285dc93c3209422c47ff904a1ffa48bc8250829105e412841690271f1441b43cd981611b4609883f0ece193c61140558176015401a43c987920f3405541fb96922d8c46f8803170a204c5ca8817174a25445da8827132a07ec3b348df96c6251a36fc75d13211b76557855f0be6245a132c2650dbe1b740cc46e18dc2237c4f049159066245445b89128b5b293c2d68a508edf190455543a7879e0e9a370c6e10dbe1dba4f0c6e10dbe1dc24efc7c5106d27763c288df0f0d276e385823f0dfd27663278c1e8b172da45b580bd01150e5e2c5858900ba0e5c158465982d605e432c49d78c3618944234491892220e24eac43106c1274e002837a92d3129c4b48497098912464ae8490930f20e4383898693a32124333878e939f07c40f5884490c3023403341ed892a11e2094c83303da04a40f042b78576218415b49c996d219cc5b549c7873a016c15849c58c6620d24e1c51d09ed2096566821515950ffe41283ff110a29121ffc3ff14b922165278a51147a221451d485d896a21724e0c3f111e70b5c47949bf8a0e197c4dec76f11be1dc24dbc63310690d0e103837a825f067c1a1812e8df7203441a46f98422059a0c6c1511101062602d8333056102ae0c6818910890206241844a80db1be446d86fa80d30de4332808100c701a40368063015526d652c871b135d26ce5ca8c2313632e946098bb5132a25824d7ca290d2220bc52c8a5b123e28ec23049ad8666242404949ab86ea21f24d4c831075616024d3c74f176515c6417858f0a0615c202ec05d1059268628f87cf0f092666202840e9327020c0de49878cba11f24b4c4a706f6199c381494f920a264a446caa1040a2a8a3fec3d303791fae3fe87eb15422a8c54c8a8d111a2a2a482c7d104c21352192c771064a1dd2410c3d30fce1b52328cb6916d61afc41b432d865a194223bc4770ca1118e23b8820888f111c2314427884e2972412c3ff14bd19464a7882488db253c602446b88d624142368b528c5b11ac5a7447588d62d321d0cbc508e9085e3e783a11061085610a882f042e18b4415414382861942497c73b133123760a18986910302bc497487590ea20d2429c14710a5113622688368b5301542d4485186862142375c6eb1071208e44088308fc3237441b46ef87e60f4c3f083c28487198441182428483198441182408d231a3437740e5905a023407245b58b6a25a2347c6910d1e0d824cfc7bf0581267632f87bb0c31266e41d8677077d)))) (q (q (ReplayFast.packedGroup 6 0xe3c1b48367085a20d44488287039620bc2b2829c89e720cc35884ef0ff218244b4429d896a12cc322882f0a96085c279829d119913ce39d8836899320bc39a84c909e510b61ca836b050e0da441a81cb096e08644178831016e20b419983d50d8e188c2a586b10fce0a74216412182260482215cc0b18022634607842a89ef146427b4527905e10f43df85268d6320bc2a187bd0ae10a1e143880d10690a1e0e5882f050e188c41a469383c62ed42398c01132a2634607847708da304c41f842b984a2762143c83b050e06940d187b3106620d4319839510610a1e1b48367112220ec0e5882f042e0e3c34982e50d8a1b241df842b07a61ef43a9898b050e0e54418829d06f61ac439d88368d63122c46d8603106d1a4e1c7836906ce22440e58217072a20c4139848b07f61cec41b46038cbe1a522a8c70b12950d662df835884e720bc2a187bd0ae20a743a9837b0cce09ca1fdc82f0a861ef414e83fa84e720ec1bd8849130e09cc3c743fb8ea619c42538287905e1e6428188d5050e0fea176c82f0b2610dc2b642e785ce0bb41e3427387c20f4c3ea4271947609c4418423183fa12e20e5c835101a072c41d82730aa208c441a836d06d20d9c1b58365126e1d4c1ca883105ca0b5c10b84b7105a0ccc18587450f622374467835d119a226a2a8c27303960dac1b4826f106909ce13988348a6f154428c86de8747226c449435989320202139c2311076132c0d1853706d60d9c1b2836908aa20c42aa827306b218dc318821706da24dc3a9883b142e0b9416b823107a6234c3f887d507c220dc39d87bb074e19c4241848b06ba27bc46e83a28a6f0da41b5836706ca1154418855504e60d6431b863110760b9416b8753106e197c4f6847d0f26201c28444cb86d60d9c1b2836908aa20c42aa82171066222428f87f90c6624042ac849710910d763a9851b11aa1da44f34359842e0db41b4836706d60d9449b875308aa20c441d8a1705ca0b5c118835d07a61fcc46982fd106e1cec3dd8359010a122c0de8119083a0dec34984390f621ac21aec83b05ca0b5c1b6836906ce0dac1b289370ea611544188217106e1cec3dd865f119a1a4c21c87b10d610bf610a840284e7072c1b4836b105a0ccc29b427192ae27ca118c8350c2e08c2137c4b710e508c61b6836906ce0dac1b2893705fa0694448883b106a0e5426588350c2620ec17e83e1042e0db41b4836706d60d9449b839510621d4c50b82e5106a15540d2889104e6234c41b873b0f760d64118848b06ba23741d1826f04e1132e1e083d304e50f563a2872b06150e9e38284a70a1214b435e8a0a87470d841ea843306f6014c358435d84621eec3a9868b0d0a27bc301827184e2132c20e87d70b110d663dd873b0ce2129c34984390d4909ce10b883105ca20dc3a9873b0cbe2334337823104e50bf61b4836b039620d44168333101e0c1a11ec48f111d084e220820d8e76197c30c41cb906a203441680bb06b220ec25581a7106a0e54418855505ca08f41b3836d06d2085c3a9835d142e1dcc05b823d105a02c41ca8831042e1d4c1b6836701760d6441d84ab034e25b4099836906ba23541098a17022a20d417282d705fa08341e987f107461f5410a81cb101220dc1d381be8ee720cc4db87f9120225a427786098dee26821d3c4e1010a156a109c835091e18844598809100e1382106c39306ce0db41b4836b13561e543c9883510620d9410b83a7042a083410987b31012201c31884e1108e22cc1cc8085139e21141e581be874f1e543c98797106a20c42aa83a71012201c27086090c1618c44598847010a0e644e781c48c1320d420185810b1218740fb88470e6a12421d1c3d30fe61f540e581c286b320d4406883506d20d9c204883b07c2085c1ac8753072a20c450b8555047a0dac1b683a3134226dc12b8983092e13bc0d181db0c1220b21d1c36706da0da41b58b55081220ec1f0821706b21d4c1ca8831142e1d3c5ce8a3b1816315432780b717f620cc54681a30c8222445c5882d017202c405d8ab71346263c34683ff148a1f7c51289b50fea288c48b8a850b862b0c4f0846b137628c43cb871112ae203c4048807177a0c4427087450f4629dc1818abf088e18b45b08803128e14e45108817172a25445d28827176a26544b08c1318461654278891907461dcc33e8c1f181e2ffc0f18bb317422e445158a05064128c646a878f0266095c518491192261c7415f89110ab128162ee87410e4a27ce321859d09f90c865aa8b4b16ba0c8211ec23d1069262e32e8a04919b285c216c98709210f5622483d4847b233411e412f822a04ba11ec835042e0db41b380b7034a20ec1b4823d07a61f543f983bf05c20e3c3a983e1072a20c450b82d705ca1fc4469882d01621ee41c081150f8e04cc4c588d50f0a19a4216823109160d841bd8449106e27bc1ea442d9062155410b842d106206942df88330396070c10a88b3106e138439d86370b0a192a216c361085a1cec41b442d8ce210b425348b38ab620da304c96d0f7108f641a81a506ce0da441d88b305ca22441ca883106d602dc1c78753077a08f410b86c311b60f8450b89f3105a0c443a2860909160dec13988368c131a5432f8836885b1614216860909a928be5508205154522ce41a8395106228bc0d2836706d208c41c787531122) (ReplayFast.packedGroup 6 0x854042860507a206f2128c82b09c22124245855a847308944e041a184a208e203ec07d034128fe3fc8a3e946b315451a4a438292051c1ab4a4192aa177244ecab70e81189e44e89fe81ef189c30e852c80df20b403780f6947f0d645004a399056129c284861d09ce1f42349c8310aaa20cc3fc8633120606dc34949ab9556283a072c0e510591dbe4d5876e82f7023c0bd4a35974e28d251bc4a71092122c3784a35976a265423b83cd03c62ecc4eccb9d1741197625388490cba0dea497c37b000a19921fbc3f7088d021e043882a8e2f16c44ec442b906215544198633120623c4353851f0ff220ac38b842b0b7a25f424b848b119e06a42ef860f04ce129231ec7bb0cbe1dc231dc6ad11ae1a9214ac8330ff2145c46a82950bc10fe61fc863c80d318ec1e8806887f724741fd42ab85560ab406f43a38e7624bc11e87f30e160b5c33683a29467302c5fd864f083d28c64f7842d06c1284638586ec90b3190c38c46a78ff219a43b089a08cbb199c32e83fc82cb059442c86a6880310045114a0b935e288a502cb73145526ae4d58aaa81f7273407d89ca885310a419040ff8fe60e8a07ec0fd01fd276631089c19192100a4dbc08106c11c5e41988310aaa18cc28f86928c53203441d41f58f7620ac247873b0cbe1fcc49787790f2613842ad84db0c5210e438b81f4936b0e442c549ab8be62a3246cc7bb0ea62362350c7bb0d41269e0b381190ee1264638886de931b087c06f49898e2213f2466c46d18250da62d9836888bf268c51488cd0c86001422f4231846213524c1ca29105e20c451e891f116525962e08641155505de51e81771475252e49a86a4923300f40b34911958627823cdcc1b0f363072476c15f0da9237652c8a2291a7168c4b248cd934620ac514882f0c8613f448387109183273c0e0445388a62942249cb71145511e6249847891671184321488f834e06ac1ab488991921ed2440c7bb0ea623243da486d932a2ecc43648778a2e1e6428285ed0a7506fe0df8877038121ce3218a8090db078c1e6483f8c861c92328cb6916d6194435d88468d4717045558643129a06521d5c83107561a8a3ebcba10f672dc45158b9085932da41648b6a8ee70c84515475f8cbe27b239ac90108551b96517800512c9170654085c08d6300143884693922220c22e6c44715022afc2e0ca8b12e22a5450844f997420cda279cabf088d03fe07f884489971b942ee442b923a262220fc82712c223b43b3436d88721aa21b5cc1b0f3630720e5c39503950da628e899086cb197c3dd84f285db087420c42738b5212aa132c4f90a22279a0fac7f3112504e641680e310da04e407941cb906a203c13981cb034607d2116c0b106662204107c4ab060d072e0e582db0d1a0ffc3ef8a25106228ec52289b514462a143f58ab7122e2ef441a8273134a20ac1b58369042e20cc5458a990dba20b44dd8ac3126602c42e0847113c227041948a8108d62cfc54a8475041e072c415883510621554419863311e220b4058836b06da017401b827306d20ccc18384ab070220dc41987f91062155431988f1042e132c3a9865f0f7616fc0db875f045a1862107cb3f106e2e2c4188555106618cc41680b1126626ec20f8c550ff22404545874f173a28ec4178a270e361cb45568abf088e2d2446f8b631442200c40a8b95102e2e945da899508ee083c53b85b105da173438e420f92aa17746058b5506421d1c5158b9117422ecc0f1846d182620fc2158473041e1d2a116c1a906c1083e36f87490d6e25920fac8310e6a20b40fa820f06d6072c415883704e627041b68369042e27fc1998881060e12ac1c08753142e086e3dd87f310f211fc24289ef04c9083e1b581cb105620dc139836706ca0db41b482110cbe21f41c9832f13fe0ccc4408329064e0c1c25589cf022a16bc0e283d301a907d60e582db0d1a0ffc3ef8a25106228ec52289b514462a143f58ab7122e20ac4168933137611c4540855f15862784235827306d61cd44e08b8b106a26941b3836506da0da44178a270e36083c3198a8d0ede1cb455f84470c5a203462a86b103e9083e0e5882b105a20c41398735106a1554406882f06d60d9c1b2836d06d2182410741f58e9e2e745de8c0b10fa0e4c19789ff06660c9c07981f5167e038c3a08b490552177446f8b6316d22d541908a2110061d1c5158815172a1d245c88817174a1d343a589a70d25083e418887d07260cbc4ff8333064e273c079884501c6086c107805d118208b23afc68508591cd60e5882b016220b2395c65f0f761fcc3b846df882e2cfa2e0c36b06d227fa20fc8330ff220c42aa875f123a20c441986330aaa1d7c2e0841e8d630f641e587d48c130f642b2c3cb0fa913ce282877a89931d1c3a4442d8ca6079220fc833106213bc24b83fb8ff220c44c189a085db240420f82ed0ac60cec3ce42ed8ff2107c4808968853b1c2c375428790da20b2139c83b101a20d20e5c42d10760a1c05b836b06d220d40e582e504dd072e0e583951061072e0e5882f106a10b441d854b0aca09cc0d281a3106618cc3d287af05da0e3c2794273871e10b41b48287106a0d9c14e8891039620bc2b28217105e152c3de82730fda1fc424583fb1012132214ec42d107620d40e5882f0a96159414e81a5034620cc31987a50f5e0bb41c784f2853b)) (q (ReplayFast.packedGroup 6 0x1fac0ba874f105e07d40d285bf0b7208dc55b8833151a170c48b8ac30606278455f846b088e07dc5c5825083eb20d441b808100ce0b6c0ba81f5106a203c41b8939042e02040ba8485105a02c4199817b045907d64078939042e02044068c5504e605ec5c58a2912b20ffc3ef8a25135e288c54287eb14ee29fc2af87ff177a2d54605874f18562fec32f88810c9e09fc5ce81f50c8220b4199879d167e200455b8ac3082a27845b48b6b0d6e094436084470c962afc50b8aab13061c620fac21701022e740bd8b8b177a2d543a7883308f2126414a89c9167e20044028539102e07d45ca8a2116ea2d8423a89e1156e2b0a0fbc31f010607da139c0b1105909465ce8b550c5a2d8440189470a72288440b8b9503e908e63fc83fa83eb30ac5fd895103ea28ca116c88110f209fc18541f5973a25e209cc1190c790206406883a80cf085c41a883702ea07d4033880f100e202449c860f0c2602040d2882f090616e409c80b1105904e60bd882d0f7604e2040c08102ea02c44164081905a2204342868b03e2020209cc211111209fc4ff80cb03f606f408c869d09c21e6409c41fb87a61b9a0fbc2d707a2148c17988e907c21c344a0833b0dfd019e10b8835106e05d40fa882f101e24e403381f7070207ec058882c83f720b4440833304fe19b44ff822d0956031c01680e283ef27bc44041398e76137c3388439094d0206199827f13fe031c071406792722024403880f101a1d3c514895907fe28943ef8c2b06b202045468091105a26ec058833301ba2cfc4d78a23150a170c3f587ff1002019c41680b102f62e2c59f8333177a2d54310861d06062adc5628abf13c2111c23a8b4916c2237c5ae8803144214e45ca8819146a2e445158b7116d225dc32882a305520e9418583270271019e03380c7061608e415540678472019a0fac833101a20ec49c882f03ea0e0428e882d110202c413f866d04e61a4a0fac83306b227bc440417b85ae0c7c2a04177816220b20bac837106a28a4417898f135e288c0ba80b7105612cc25b84b51172191451882170c2e185455b8177101a24e441d81a3105a26ec1c0817b171625641ff87df144a2a143f589170c8a28c44068c55107624e44048807177a20ac4d18c0b0e9e30ac5fd83a30f76193c53b81f514fe13845ce855f139a2b0c27e89e10e3225942358abf088e18b40fd8b3e83e3085c02e8863075505fe41584d30cb205fa0bbc82d06662d544ac83ff0fbe289454287eb122e085c322828f0aba203462a883b12720e040a289bb177a20ac39d89a30e9e30ac4198a8b08561fe450089c30a3a2a6448f88630cce15642f286dd0e22024424b85cb158613f407380df06f628745ce8a7713c217040bb84eb08d62afc4aa84d3088e1774042862d16960c845b088df1456200c5108b97102a20645d28bb5132a11dc1e681e317662e845c88b8b05ae26b40d586aa82eb1d4c41a8837042e05d444041eb90561cec043843313d505ee0bd89ac83cf1ae43a84175906a203c41b8809100e085c0ba860f0d0a1a2c4f588d710561cec12889ef090608dc26b855b08721a6c27088d50d3a046413a84a70cba1094271850d07c611942624175842e20d441b81f70d161a1446b827f101a24e44048807101e05d41b08251042e20d441b868b0d0a20344078807101224e413f88d703ee05d41b081e7071a0e7c431882f123e23244c789af144620ac514861d0c162adc0f5883b0c8225641ff87df144a2a143f58a7714fe157c3ff8ac313c211ac415861d042a2ef45aa89a30e9e30ac32f81f103ea1e5c29687950e220e643828651100a20b44dd84fd0e32259455f84470c5a2d844a38a21102a0d740d182d707a20c44177831d11810d765c5847d172a0d743b48819146a28f44e18b91151a10a45154251905607d427082510872058a147c51111aa0a3c4f341f591aa09b434e41f18f32144446a41eb8e7620cc3fc8a3f0a3a156433586670dee1bcc46a8497051620b41bd833305721b0427087510a59079e404880703e905d64318b55145225641ff87df144a263c4d78a23150a1fac415821718560d64241808110662a342e18091105a1ffc199821f01c22adc56189e108d607d41818abf088e18b45b08803128e288440a81750c3a13b42ad4175907620cc3208a77151a2ef462a898f10561cec3a78bfb0e82197c41981a3043e0e341cf8175142e0e9c0f386ed03e207ac16b83150b0a21123a0c9830e4a22742ee832114562e5c40c8951146626545da8b9d1749161618e831083ef1a2c342880f177a203449c88091192201c5aa8a2912b20ffc3ef8a25131e26bc5118a850fd630ac418842b0b0a27ac4be8ab70c1e184c53b8a8d0b86245c561830313c22afc23584470c5a2d844018947144220540fb8641131e28a451d8461106220ac39d874f09ae25d459f8b4916ba2dc45158b97103228d45c987490e8e17743a087251376117a0fbc3610756146c46a858903ee09422c2c42b10621a2c342880d1076202440381f5034628dc4068807101224e421588d7119220ac04084951056120c418873b142e28e44188a17107620ac39d861d0c160e9c2c286710cba0dec16b852307c2014a51cc4d708721a6c32e4a3786c2146c46a89e702320a3c406883b1012201c415873b0cbe0d742708793146e10e40b184db1472) (q (ReplayFast.packedGroup 6 0xee41d786770b9e0322120c1a710a501b61f8806c837b1afc423406d84f601b2081c43702c6081c2b940bf90ae138424588ac80db01b41a0882d0206016c1ca8333020e091c125825d04b227e2036c27b00da188c4168661106e1cec21e888b017e20b4330806d106e1cec44586870fbd02fe26b8395031202fc349406d80da20aa0ccc5df0bc2232c4194073835601ca036c82d0fbe2034204805b072a09ec19983130f7a041c17582a1064e0c640de82410496097441680b10cc20f84036871f04e61abc1688189017e0bb2036c6c3105a02c4381806d0e16024442f849f07221c8c0cc47df84f623aa3e2c5030f321dd208dc1a50805033617084ab10e2016401a8843087e20dc185879d064e1a941c182d10569032602c8843006a0324066811a80ff1d4c41b87c313da25bc2e587950da61ec42ee406380fe018a0dec66b0561046e052811b037915163f9854483bf20cc1ef813103bd1f0641983df1175042e53f88ef09e5041e083810b05791e2e41680ed10c11dbe1998a1487af054c1ab42ed84b20f5c1ed82ec8ed30fcc406883a865b2aac19647638bf2274c10247498f1e230c3c5474194fe2a0453b89830c660b6a043c82b096a021a39cc4390fa11cb641589a513f91c5e46d89f48e1b2dd41f141cb940617cc21740678396019a37fc42f0e5a17cc50146e193be1b364cb86188bdb15642f282490bd91a8e487894d08511a4e4f7866d07021ee2337c8c506f5196646782da8c3b162c1c589c888f329dc54588330642239c23c460b93de1b32304c4a70b421422213c277084d17b63c682bf05160dea287c8330c6616c428745e78aca21222e7c7f3046e11fc2e786e0853b1fcc246829c8bbb24340cc860487432ecc1d045cb8f821e4c3bc43e787ce1c42189c0b1062517063168b6082c300f40b0427583460d2c33b84ab04e9144e4da89c8815b06bc056450f9066144c2f6850e8b6727942ef454f8a9e23fa079c3cf01e5137645b84dc8b371fdc1f084908b332124425878c8b0b122c508456589161c2c378412f829e04ba2adcb4b088e2cfa2a2c361109614043b84537835a0f12227c3d30fce0efa1fdc3fb089d144641a85b10c66100a241c4830cdd143e26e88b7113d14364b884f28a1716642cd8846810f20ac39d8433010d13ee44888a1092113c645083be89db037423044e396ea0e9a262c4ab095d124616b850a88f325943518aab0c86001446940f3879603ca237c3d70ac911ae3ae85bd09f6143c4f34465967e111a22eca7714fe1c644b24453974e2ed2223c73f140a2d543a3442f94ee18e45018a131481028645a86ec811b008404680a0885705b40ac849086b312cc1ac442988a6293a075c08d01da03aa213c2e11255109628485e684cb1d8c2db826488471ffc2354421922e11aa20ac7ff10010ffe48b880087f713c422e43e3944220521e6ca21172d0e9e5108b94874b109c512436987fe2892196cac513c10c8652d8a2284df02dc13742db8e2e20d2155c6091075086625b821885531f1450642a3832e1962139c33b124a0ad20a1c13f028509463ac8368847b270441a422f8b6614da116c23d107108262ad882a83fb07f410441f78b7a1d6428e85448237046408d41f180ba108a0bac05d084102063b785c080cf085c41a883700ce1a2c440406783ee20d441b8067101e02dc04081750e9e20bc40689390c2a2adc0f88835042e20dc128883500ce05d410b8837101e02dc040893902f608bc416833304590946322827283e307c4514895907fe1f7c5128a7715061fac48b882f016e05ec5c58c55177a12cc41689bb134a0b6c49984fd135e2cfc511880114fe157c38c8ac312ca278412841f1874605141c081f1105a26ec151833301ba2424071830706160cbc06380c1064e269415581a30422218c1cf838d1086273c23784aa846f0c7c43c41f782ea20d441b8067105a24cc4dd81f7101e02043a7882f18562cfc406893918aa2adc15480b702f62e2c514895907fe1f7c5128a7715061fac5458a99106603744d78a230dba1ffc4008ac313c211d45aa8b61100614e45de882f09660ab44d28831147a260c48f89550b82177439c8447128e0c845108a2b172a2e4440c8237174e0cb2154c64505510cb647c832c83ef20cc41a883700ce05d44168217101e02dc0408333119224e40bd8753045a12140fb43a38c8a28c21aec63311e10c0e5c88ba7176a1d3443642f385ae0c32033c75300cd0bb641680f305da2112156c8330b7e126431984ee83eb20b4077893c80cf20d441b8175105e085c0408067134a0b6c407893903ea0ab40fa8835106e085c13942ad8556218c440827f13de210c1c084ab0a9a0ccc41642ab906a02044178175127228a44ac83ff0fbe28944d78a23150a1fac53b8a7f0abe1ffc4078bbd101a31543a788311476118441689bb126602c44f9817b167e1c644b28b8b10022b144f0825184a2111c55b8abe8553085c41680b10552218c440827f13de19b44218a1a855320cc418851f0d262202151c82d066602c417181af015a15042a680c1055a038a14ac449085d09d603c80ac84e722043f989ef0a0218f211bcbbd064228ac5c88ba7176a26541e681e317662e745d041f791020da44f741f5906a203c5de880d18aa24e4514895907fe1f7c512808100ce0b6c4d78a23150a) (ReplayFast.packedGroup 6 0x20cc26e85e486130894184447b84fa23d2140c5fd0ec50636140818c884f0d1421343598d920d6217bc2f717590f8600e801903250266011801f032500ce082803301310ace23d82b282bb057441743bd834a0f843f183bc89631fb43f8884687af197c221427184e20f5a15dc2b910c60aea251c83b111e22421fcc82f0f7e10f4294417589620fe40ba42f7975e0bec17b449582f205ac3e789d08917052c417448784f60e540c4446f905a0ccc02d806488b722bc22d445d8d160f9442e444586f619cc1b641c38346273c0e1443f819a10de43f817c886318843e884b90872122442440ad863e0c3a03dc07b015910ae33582b088271da441a43f79846304c4b0899513b22eda1f3c55710690f5e51d8831105e289c38d88b2821f043c37e43d58e1e1c4c42341e58caa07921dfc6ff07ce280a0f0c74f17190276419866506f216bc04e81e08103020427943a9843e1e2a052c085014905860b08378840308444c9419d84f20672092c125040100f64ef803c822f08443328063022e16ba174c2e90d66104a1d1ca7f0b862a6c36e41918b2e064441842ed84fe1a1c049405f8e7a20da023c04700be0c1a040c98f0d1a291446e8a810ac202041764387887a1f0c2ba4313863e0c4a1c2c73b0ac900f6417818b007a269a1c1ca8d1481023e416808f131905960b2882e865320b44dd893312ad0c66415873b09ad0ace24a844a84970acc44c82b8832b0ca449d4193949e29440ca882f0e3620c40c9824a8613024406f430584f60862180c9a5105620b44dd8933085d0bb64c7868d148a2374230864308ba29dc31c83f71426283a0a1c9ef02860d82175c43b0ae50ba647e86b508250b9e41b87c30d9906f635d81bc85a310f42b642cf8e8a0c42165c3f10fbd0aa641684190552127a045c2d301150b2624e83a285530aa430042c7856a0aa608482b0819b089406642a189561dba144c7bd0ea604d212ec539102d08d62fd837a841713fc3ac87708403052c3988184833b06341ab419b95422a8c1058a2f04020b2c167415b90e20c2209ac5030f321a72091c92f07d5043e33586748207229441b40bd8926156c16480bd145e280a078c6730d51035e1ee8339001102fe493858c8147164c2b7406d80da203441d407f912a20da036c80f101a20b4199805b04f61da4036876506920d2c3dc876f012627ec18589e309561ef402a843f051220ac1ea88370cbe1a942c287c504b901b63d882a100da09ec3b487a90f5e1ec41ca89e306e60b943d2882d0666016c05889ff106e1e7419380a300da20b413d876913fe08d43d787b10f4a02fc036882d04f61da44ff823510121ec43d282150c46186c307883704f60ccc058879d05c2278c16b82e5072a197c0c4844d0c3219ac129843f02860154255888f0702048c1b0807f093e126424380d6817f20dc13d882d066602c43ce839513c60dcc16b82e50a96016c44d865f0312113430c866b087e050c02a84ab017e17fc4be8402817f20cc4108103121a212415440a384e602fc419821f03ea038c07880c300aa12ac09581ad0f060614087815b0b2e04d4051819b033a0e141c142a19056093a144c43f072a09ec41682730666016c19480c3106e038c32f88330d4a1f14069825d8ce614d2127c8370e7625fc41b42358ed220dc13d882d066602c43ce87a90f5e1ec43d2854b0c2a185c30888370162278c17082d705ca016c13d83950cbe062412e844d0c3219ac21f814300aa0d8449884ab046a1b9c33883d30e160b1c44783c107c20a24412821f0256285c20740bf906e1fe406987850a2e14d433980be820720b405883df01c61f5406181ad00aa12aa069c7f90aa102fe35788e30c5501b63d287af00da20b43b487df1056188c13d8333060e02dc18887450a9602fc3b4882d0fbe20ac13d83110e8a0ccc18380b701a620ac31183d30db60f1c26a8833086207dc24e40d38c46034c21e8836817f040c127833300b602fa127c833078e0b9c1e989870856093a139c66b0311040e4158103086e11543d886e0817f1fe44158623100e1ea440480bf0f1e19ac4fc40d382c6135448286d9049e0fa2036c82d0ed21f7c415862304f60ccc18380b9016e152c03684270ede034c3d787a5070214dc09688330a8e100c0d285bf109e0efc42883d302321dc42b5865713a909363f9824c80ff20cc41b865f104201fa12ec38109fe12ac02c8843075200d2127c8490eee262c292424d8f8626fa031c66500c60de2125c19106f101b6036880d1075091e10f84a283c7078c3eb8bb2848720dc3448444814f029c0dd411d818a0292080c4bb0b6902862b184a70141034e0aa83d6819b04cc2bd840e80db09ec03640c9868211ba036c661106e1f0c066843d0e761864343806d105a20dc3e18661019a1cec21e82e900b60ccc35282e50b0a14d433985030c460fc4064854b09ae15d4226868305261dd2066c3f1105601b417481010486092c12e88370f8620b402d8661072a032439480cd10560324180806c819b041c1588259068220ac41b89e3060a0bfc3438619087e015406984ab093e069c09140c980da0ba40808243049a0e1c127811d0496097441b87c3105a016c330839513fe0ccc0588107019214d44ff83270666278c41b87c3072a0dcc0c48127019a096412083828193278c17182e50696))))) (q (q (q (ReplayFast.packedGroup 6 0x14840f343b58bf207cc4194353886e103a1a3c34b06921ee2084c35302110d1613d883b11220b5c1a583490edd0ad604b8b3f08e904261aa82b0804f085c3e78405004e0ac441882b502121cc218cc99d106d0bf641b83d10f761b3441c42cd86661ab215ec48704f60ccc02d81090a690a8e4188a3b0e361afa138c3a31221084e41b8037006a084c4154255832a1502120c3c311461342107c14b12bd07562de89e683a3085c44441c984e21c920d8c837105610f4311824f063227ba0cdc1bd000e0b320aec1330a5616020adc5ff175904de1a3824081430c7c0ad409790062d545b04001905a00044078834800326ec06e8a0b0392260c0008a29026e28ec04b84610c86117c1f085a30db226ec0e4893308e202c441a86330aaa23c402e8333013602820a6c359059104de51489bb01ba282c0e4882f123e190c39684fb106a04dc4dd80dd141620d40e489830aaa016c1998a29105e247c321872d00020694310814d066613ec058847b111e12ac13b83f3060d05364d184fd139a272c27583450c661f7404d80a0826f06ac3b48107134613f44e689cb01f613ac36c4107866602c410740a1906a147c31986210f9e15540d28511096a12cc32287f90bd9026e0e881d501bd025e0d18832807f263c230402f85ae071a000cab709e620d40008097013628a441781a5034606ac4198a8b05460ccc48483b7131e282c34881c91306053431986fb0ed2028401780b7076a12ac29282db05fa0954213831108122a5423c83db155611845508aa3147606c402d839d057a041c0cd8205026e00fc0ae40a1931e260c51486910356025c4848333034620bc049830b13f60c1c0ca84ab029228ec41b8461014220e21dbc1ab0002025c15189090666068c55b84f3145220bc41580b1131e20dc50586910392260c27283b705ae0b944ff820f1072065451d84610141139641581ab012e242419983f30a9902863218479120e168c32f80a08547203c41a4001931e0002057c6610dd90006514882f141607244c182a3147611844dd845f000209f40578057006d0006505888f106a07244c18a29054628ec23086430b460f8436c89bb08be24cc23883450002139227dc00f002e223a151c2a304fa09dc44742a3854620bc41585a9111e09541ce818885470ccc15180bb111e018400b89090d590a8e1998a0b106a07244c181a3145220bc0d381ab09f620dc4d1850f09560b5c17288391212009439d82a30db205a40b58711137613f2287c1ab101e1da40d38909060d0a8e41c8a29105e123c28789bb0546262227dc769101e069c107c90908f6083a272c633045e13ea1ddc05b06660a1a04dc09b080207244c78982877320c4098881e876b1ee441643b38cb61e5c2ae4345834620ca04dc835105a0d141dc83b501360ecc1b7880f00221dba1d9c3b30aaa1a8441b43b380221ee43368836868b0d141d983b907760ed42cb84e5131e282a272c8350392263c4c185550d4220da1a2c34507720ed441686d1106d0d164478001068a26ec4d1898f141607244c1882d106a20ac3b28a29105e069422f84fd08c227344e580fb147613ac27288490db2114446786210f9e08f42bd88d48db7068c28888328db329dc0d18a7f156e20cc5458a9509e61b9455546d184fe1a1c47546bf948a23722e6cab7122107260d18ab70b99034641c860500be03420e3c909015906160e481c703091aee3c488e10f0d1ad641b843d133d040e41b8687105e20dc3df81028d672a6455742d18f7e0b42293c0fb0dc9040e41588370e5e10f42938103129d173e3a987cf0f1902fe29f80be8aeb08a42c644df84f6173a20dc5ad0ae9060e08f8182855f123c26f40538cce0abc029841a8bf718842fd46ad84aa271a2b5c56b105d1a4e406883a8d13145c33ac7990ea61e2232cc831025a0e7420744c5898a20ea11dc12b109d068611d81a08caf285c41845a5886608320f2c18f0b4a20ba01dc3610076079217acbad05ea2eba09cc1c1038a0f4c09c420d841a20da2e7c27f0b9d0e7e1ee8009873e00222aec779117a1dd2128c55d04a118ae10b89988bff0f545d741058f9e285a018c10500620d5a2fdc489041115ae21e856a8bcb10cc4ce45cf910220da045c08b049514f629e84f68ad3231c2b445b59722144c249454f86c204643ac854e8b2f223c1a4840884931794124855885cf10d4173456d82d6056441789270ada10ec41b442d8ec210b22c2c1a30b5d15d64908a2d03251596015800305ed079636881e48ac720cc41884ef092e1fe428f891512020dec42486670f21158646886ac8ab70d2c255447d8efe302a068c6e908fa0214068455785ae20e21fbcb91174e20744a8882707ee1d9a2a4c3f104f61522278c83b09e20f0a1a1c6330c0d058e0b189050685152616b83128a8f1204104445b906e116c3574271931e09c229bc86509fa20ba12dc26b04b6177a294c641121e20ca1d2c3a5149e0da44ac8a29144e220c52844bd816e12f210dc21b1071111622288368a4b282c3a040a1814220e2040c9530101040e081882e89f7196441a43658fe60d9222ec13b08b90ea61d4882c83cb1d5c0f240c9819220ea248c4911075137627d883a89af161441c429d853a20e20fdc3d103f510b6362842c897722fc41942df8a9220ea03dc2df00f510ae13f842a8973) (ReplayFast.packedGroup 6 0x1a9c1ac864914020d8437b86f5070220b42778067011e242413940e983f215d2069c7f90a3e1f3c35386330aaa1c742f480910932125c416864514020d841998257057e1e3414787350dee1bcc1bd821f0776037c41587dd03ce03da022c08b0ff2147c3e786330aaa0774416833304ae08e441b880d10760a2c17282d71072155431987cf0a3e1a2c3fc88071012011422481a90f761f8406987f905220a6c4b48323062e211c254823481a7162406987cf0ea62862069c0d30cce04f2069c83b08920b5c41c82e5106e1a2c1bd85e301a501162aa88370f9e022c345880d10760a2c16b883906fa12ac0ee851f0c66163402281b301d208a43dd87e081d3203441d88370116077414582e106fa12ac2aa87cf0d160b9416b8839105a147c319858d052201140d9858104ae02c4171813b0ff2201c4048969106e18cc2aa8295111e0a6c14887f90f9e1a9c0a3818f022a05944c0884f1022047c0b980e909dd059628f816510261f8418b852d0b9d0a56417806d0d4108e638e85e90122125c143821f0ea608e209ec2dd0d7501162aa86330f9e147c2c0858d0d1604ec09e86a710aa21bc4178045028e063c11e8215022a059a145c82d03ba20dc345880f0aaa1da43ef86a084af017431d41dd906e1a2c41586a7027a233c219808b0ff2203441d81dd05ae20e439d831883bb203c41b868b105620b41998555052a147c3e78633101a20ec3b481dd106e10cc345837d0346223c12485ed04ee1d943d089e9058218641bd86610516095c35d41dd906e10cc34587bb0d4208341a28838823b075c0ee80de81171fe428f87cf0d4e20dc407880710121da430b860f12fa1034353897d06fa16fc41b85bd13de185c28f87cf0c66203441d855505c60b842558609106e15542df85bd13de1a9c4be86170f9e147c3fc8753057e1e14335878d101e203441d82d710720df425582e50b62183c0d28633100e20243b4805d035220b419985e30b1208e448e831b07161c2c24b84f502c602c426983330f9e20dc04580230d4202c4199883704f614743ce82fd0239022e04587bb106d022e3da808b0fc1134e07184d30bbe1bac195829b0bfa0f4c42386d30b5e0c5c149895a8c1316342c0885d10aa21bc415882f008a063c304440d881a20ac219882d0666137c2e784e113d21f42206c7cf081a137c2a646099486045437c45e3905a19ac41b84870d41117e417892706f610ec22f43e586c20f944e14427832a0c2a054cb4b0e7d029e05480a687cf0f4c213415782ae0f9c41845e18c1220d225dc5e3097610fc2f046d9939220da36bc69107c50b5605982d48d9f0c841518a288d6b1c6c276883e8c5728ec315441b883620fa356c3a70d232d545ae41f5905a0ccc0fa456b905a02ec4c242cd8bc603340cc4017905e1f0c2b54015802e005448482cc8883110441b44d3847e098c0cc432189a623741908885007d0d4e1a988308d1b0f4c3f483c2808720b4418846f008519fe42c845909e61904318464791ba24fc06e4643907e24fc2d1463b80b61602173c2e7106d182631186068a171c2428586088c73244415a45c38bba170a13cc2790cfe0d5a29dc3b50a7518c6545883e8c5b20cc5468641065b2a5419640dd81ba2374190888509d918ae2bd8a4506420a8c51484ec8c0708b441c447989ca21cc514871b08f2289a116c65f0fe61c5c11642718fca09c222bc57b08ad0e9e5bb83a6879b2ddc1e643e396ee0f8a04bc62d012d17fe3168b6288eb11d404b45fb88ea2d8a279caad09e50e961d28a828bf30e94542400b874a002a1b4c369150517761b48a848b530da400545378a6e1c622d1c5370e49139629b8a8089a7263c3484431931e1a3206ec0dd0d210ede218882a84370c7c10d434d89a620aa0bec7cf02f9054e27288388227054c089420f841e20c20aec3b71061053e0a7834c825b04b40ae43bb877620b22cbc80f106916463e7862a88bb17ec415433d866620b20f6c6c903d901f605c807c83cf13a40f34241867a20aa11dc2411075067e0cf823a885b1a14216413f827e1172138c7eb04e210822c2c833151a19043fa457b81ba1a322b7c833151a1904359456990662a2c2f986b28ab320b44dd893308ad14d61d28a7700162a0c3f5445f88be20ba295c3dd139d122e036848a807300e41bc41cb8c72072a292c82f106e20ac26883f90d6a0dea03ec2d900f9058e415873b02c5147613d89fe811f20b4199808e82fb101410b883102fa21fc315443f90620894099843e8a1f276c37643398cca161219ac6310669020e04183d107050026111833900110e0e0d388e88397072c1c144fd8a3a156208ec49f0182047227dc2cb1059023e416805b011d13d60b6815912d113ae3e682e8886f18ec41b434f90620e74098834f043e016c21b44e58fe6180a14fc65f106d044e089811f06961f1a119c233053d134e41b843903fa134a268c82b087a241223cc91f10610a4e41b89ef11c90a3614682930d390e1645385dc808312741c240398072010407144718dae20ea1f0ca0516aa1d1a1dcca0306a30f842d686e4869f20c402d839d07710cfe3a986ce866b0d441a7833f066a16444eb864688c31e4c1cd445f8ad215ba213c7e909e1102632a8360876f016c27a434d869625b219ec8b109b50cc63e1813483cf0d3419e833106a2)) (q (ReplayFast.packedGroup 6 0x20cc2dd81a500ba20b43ef8333043e09cc188809313d20e7c18e80b9017602bc055867700de04cc1de802713b9038611685b1106620e416b8837046a038405b828b04dd038641b87bb045a16dc4f788810ea60ecc11a880f0c42038441b85c903a103862dd85b1106620e416b805d105a0ccc10f85c710820bcc0be813d03b20dec0d980e0845b20e4407826b0eca0b5c41b8043046a1eec1d98295016e12d4137825504fe0a2c116883304a21fe4148866e852b010c310823c84d70b5c021880d04d609bc13b827d09450a2e416821f051509ae310823c82670174099857d10450916310823c845b07e41b641d182d205b4426411d912e0472055c3c901560f641e1417f8ff61a320bac83b06820fc42624167905a1ee404783568087184c021411f84f61152024c82d0666242405c8048823b17441bd40df89260f32024c04901bd02fe32f8544808f21c40bd4043906e15fc112805d105a0ccc023839504f61ebc3d48273017e052c21f811d00861e143fc883302ea180a05fc82f0a0e1332023c837045a20b46158047023e203c05889a301722adc5de88c90ed2203462a8b55106e26ec2bf82250c4201740b382771212290c1c0826b0cb220cc60582950c9e137c10b8bfb017d059e406883b05ae20b4023811f01620ccc30a880710121da441b857f044a188402e811d13d2059c3a987bb02ea20cc3fc83b3015e225c270855d02fe0dec24482450d3e074425d422d845a20e214ac087029905fe3fc87530a2e1a240bf88d4852320cc3fc828f81b21a2424c85d882eb1d4c310882d0162185441b880d10760b5c3b4833313d2059c40388090afe02bc14b84e102ea1fe42ed878d0f1205fe10b8272815f1d4c3dd83b30c42059c3e8845d015e0edc0d4837b0aba0994204411f846a20da023c83702fe203c41b880d10761da430a882d0666017418482250832037c11a804704fe201c31082d705160c3412a883302ce06cc3fc80d906f61eec26f865b042e116c08f84ba82ff08b441c4047808e13641838093061627ec1708839018e22a4521808702fd0a2e416808f121209ae095817d09bd047608e89c683cf124c3b986b703cd05fe41c848f0c420b241c08265095605fc2208054837b09bc0de42678d7604cc0be4247825605f20f4c5c10221061e5a48186837b0b3c26a418f90e6216209ec1e9027905c61c8858a82cb1a7c0b240bf971a2cfc51e800b0af6291432385f90fd60ffc2b4891108ea14e44fb8a8b1066247c04f84c1031e05c451484ed10e614345a4811116ba02fc0de86ff092608e64bd858a846b20bc28384cc83cf1c4437f41dd901a20ea0c3c5ff0d59019e39d80668307061c0c141bd971a0fda0d9c97308b905c6283838682cf07a439c416589c2157209ec1b90949047e31a82e8823b0d6c1b18352811b23b441d406590660064046403980ca00e2088c945074d042e320810a821b190422c40f794ee19fa074c82f0f8615c449382eb06f5034e1238832817f2cfc39f8447074e0fda057c6210a8d026e2b48a770745022e5a485fa80cf18841574045906e203c406880710121da40458045017e019c3a9883b0c661f3c3fc851f0bda20dc06982bf112e068c50c837b04ce17d4131826b0f1a0cac2eb87850cd601743538555105a0ccc3dd80af04fe10ac15c8111037a1e4c2968399013620ac29087510dea19c416b80930432148c1e883110fba112c1ee831d042a153c0e140af86661e1433588370f6a27e41a2824b0b1220e40de831b0da6197c357409b866602c417989ff13f606543384067905a1da44068809101e034c28f85550c661f3c2c682910b021fe441d833304ae019c05887530f0a17b415f866b01c6026c0f9889706f6121c131811f04fe27fc4fd81fb018203140e040678ea620ac3b4880d1012201c40785550c661f3c28f82570666034c2c6829b052216043fc86a710761e142f682bf0f1a0c6c335837b0656121c135826304ce211c29081a301d2184405b88cf0b8a023c08e8381087a12444848839056227ec057806681d319ac4158209115a136c10a882f0882063c26f86a105621a6c0b8875102ce1bd4159854e817f1da44068809101e20dc045804501a61fe428f87cf0c6620ec2aa80e9017e03dc0bd8839027a155431987cf0a3e1da4406880f106e20b419980bf107603dc0bd883901d2240c3fc81b9021a1e143358487023e09fc46b879d0cbe1a9209ec58d053607fc2d0810d0f1a0cac0bd8839106e1b4c32f8436823f1554350410d8f5a1e843f040f7816220b205fc045011620dc407880d1076201c40487691056043405f82550e76155a05fc769101a2024403880f01160114086882b106e10e42aa86330f9e147c07487f91076047c3c2866b017e017441b843909be136419e8093057220e4360865f086d02fe3b48809101e20dc045804501a6147c2aa86330f9e163414d815902d602fc3fc80e9105610e408f878d065610dc330833d100e03dc26f863e821b15543198903021a016c416410d906e20ac21c86330006034c3fc851f0f9e1a9c41d80b70bc208f416d882d105e085414c83330ea61e143c6866b0656104426f879309c20ae4290843709b6198432f876b010a20e41f282d707a20ab417881a3021a01a208fc7ad0f421aa207bc5a1040e155431987cf0a3e03a448181690ff2) (q (ReplayFast.packedGroup 6 0xbae4ca881908ee209c17543b5901a20d21d5cc0b0c9e102a04cca27105e2cfc41b86df09920264490861c873f29dc5138a8b0b4620cc41783b9085d0db641b866d04aa222a135c95704d61ac207dc83306c225f428c84b8817b2d5459f80fb16922d744dd8a77134602f41b6897b0b450db653b89a3064229fc54a8b3f106e20ac19684930b4605e41b64103905620bc31181028733005416b827b0edd07e653b8a27064229fc41780ad08ce11644a68a770cfe116429481f882b7056c0eb432d96aa13cc49180bc81f729dc4dd80dd14fe2a5441689a3065a11642798005145e03ec2d1439181fe29fa196c0dd14fe268c4158a9508b213cc135832c83970da414b40d9937620b453b8b3f16922d7406c81e7085e072c24989cd13960e444b986d886b7111c24981cb073210ba11cc9bb047220b20e5cb3f16922d740e542f18cc2021437182f0863f0ccc3dc8092858b0a9416287868397072c2324239863e0d6a0e5c4930472072a1adca77134620ac264835b02f20e44446899082e32d245aa8b5d02e10e661c881790e210db6289816d0e210d6e53b84c90492006c2c58a2f06b5044627181110492006c517845886cb089412b417194ee268c4158493017a05e40e4871112f605c21adc97b082d0d1602e83aa86871b5c4a1431f94ee268c01f883f063e20aa186cc0b06190cf65c888191469064e0c984ca82fb244c0be432b937620b433f813d139a272c4bd897308510c7e1df816b063d0c6e3278c22827b0c6c195813d0b3a02b2196c7110b450cae086831a864719fc22c895701f628ba18fca771406149c0e5431b95162a5441984590d4619fa18bc4310d9d0bce5038c2b05e50c4e2a186a086130c24190430f985614ba17ec78118150bee5d682fb05f90c1e33e81c7060d0c36503864f06190bae0ec833705d50c3641382f285d7233417541f5905a02c40fa4309927e1afa183c14f07f50c0e5d082450f6503fe06e893f01fd0bf60c38b49057e2d744a8882703b20fec0a7852f1846281c4ca88fb05722ebc5d087150b69075e40b88fb12a2075a179c1d905d7308c1fd82e98a5e053a164cbff05910b563ec8c2085a311b441442cf88da3052166c96110510b264b08c1485832e9c5db42bf974a206a15ccba5176d0abe2d487f485331f943fa42978b521faa0eccc550fb5071e62a8594829f3154331414d8c8a0f920a3c7050a15051600982d482570d0c41a41138282051429e4101834e044a056c0ad0a6d03d60d3814e815b0c84272407b85a220ba037c8330ff201ba033cbad175e00ac38985a68073203c41b822d00ce02b401c860300f620b2056c0ad007220cc1288359106e1eec4f785a5029902b6116883905ae0c7c49c880f0a8202c44164039815a019c23d80391272203c07a883681ff115c46e40f5845a03d41c084ab0da220b207ac22d057220b2056c839063e00e413f8939101e27fc4164039901e20dc07a8039016220b201cc039110224e41168067105a023c10f8247020d01ee10f82d700f602b40a3812b0b22137a07ac29910660944116882d01ea040415c40f585322694407882d00b60ccc01c829b0862019c48f855911ba17742b480b1126626ec4068c550e9e1fcc2d48a8b106617cc3fa87f90b621d4c1168c2b177a20dc59f87bb0cbe220420a8b55042e1f3c3e68a3d065221cc14b82b51272201c0bd80ff1716071c5a48539030e07645ae881909262e445d38bb5132a11dc07a84bb061212e455b87810efa0c0c3bd84c90a0e0aba080c1010d1d0ae613f88370d1627bc24e8485046e0ace313830e855f28a437f40f5906e17c42f586d301e90a6e3a987b70f92222214cc839105a08b41f980b1045a203c0bd41258a72206207fc91f10e62adc2864067901e019c41b824d105d019e11683f3045a20e416b831f0a8202c4416403980720fc41164039905a019c07f821f016209ec15e833300b618041ca803908de0492033c06700da20ba033c839045a0b5c03341c78e16123414e81530d96095207fc82d10661fe41fa80b1053209ec1ca833300b6122c41b879d038e1ec407f4299901e0fd441c831f0a390a5e4198a8b0be60cb20b3c27704fa059a14ac3ef00130f740044103905612dc2a581028017002c2c24291905a24cc4dd83290c850a2e20d8a02823b1fbc08e40ff81fe20da0fcc9210b5a07e20ecc753048a076436c41e78d220f320edca8b10661dcc24981e70dfe05b40ed4183828e060a137c227097e12f2135caa3076a2a82124c0230042162a122c15902d21b620bcc179032e1b6200dc0190036162a116c80d107507e64e9819283d721cc55b850c81b32cfc232873f079901be037830901b1076e4bd851283b321241b241b983f206e435241d7932a315420f41d18f921edc23041c7906616c424b85ef059906ce0eb81db06a5019e13d8312804f20dc0138067096612d43dd842d017d03d644484eb0d5d019e0338043106616c41224067804e20dc021862100ba10b40d9823d13d606a407a80668367010c01388370c4210b40f5823c81eb03d4416417d84920dea09ec859021904ce3978254804f1da401340e1848e2422057c3e1172101ee03d81c6815729143234027804e12cc2dc80430c4208f2037c8330ff221a2013ca0901c220e4116880f106e08d40a582d704f60c541ca83050b62) (ReplayFast.packedGroup 6 0x203426e4089905a20ac018883500fa20cc044880d0132005402a4099906a20cc41886330aaa20ac018807d0112203441b883906b202644158089106a20cc41b868b0d0a25f441c835900f620c431985550f4e158a04cc6a1106e1eec41c820d0866197c22d873b113601ec4188333068209ec064809905ca26cc26b8937070a0ddc1e987ed07820f6c0a487f10fa6066c13d838f0666126c15b805706be03d4255414990621eec0a4828d12d5052649a837b04ae0a9c28d8142813320dc41c865f0f76113c04c4055826e20e441b87bb06b201ec06c820d0206110417184ab1212290c02a40d990720d643dc805b066620dc39d865f04fe1a1c4f782a113f611ac0a4805509ae110406c4103906e20e432f87bb09e20f4c04cc8a701321d7a06cc935086d022603e84dd101a20d203ec07d10721d3c5c58181167e10c453b81cb06d203642b78415151a193c6058835011230ac5aa81e1156e244423a89f70a72075c59f843114ee072c1b4856f082a2adc48884750a722d544fb8c2b0e9e2a343a9880f020a2ef40b18a2916aa26ec0818819036628d20ebca3d061229fc54a8111101e2ef45ce8bfb03ad078641a808916aa30ac03e88390e9e2e2c0c08b3f086229dc0e5836901b215bc20a8833151a0c5c4078a7f177a18b423a89f70a722adc4dd8a77062e29fc54a8b550c8211640888171067906ce05e8b9082c715543e7882b106e1cec3a987bb087a188c0d884ff0a3615e41c385310c2e058a081ca77134620ac271811102f22a543888390811301f441c8b8b0302036441a8ab7011201b45fd8a29167e10c453b81cb06d215bc20a891108ea14e43a788330c822a341908a7f152a11640c388190c9e302c4078bbd12a22e7441388fb132a281c611830707562ffc19b8ba1017a2e42044c0d9156e01f40c08835167e203c5de8b9d1376193c60588390e9e2e2c2188a7706d215bc48888330c822a3418b8a7f152a11640c388fb0396105423a8539102e265423b882702e22e445d08337119a308c18383ab17f62ffa03ec82d167e10c453b81cb06d203642b78415006220cc0d98ab7122211d40c08891151a20d410f807d01122cfc4d1843114ee072c1b480d90ade1054018883303662adc48884750b3606045468753106a20ac40787cf020a125426f871102062a5453f89bb01fd022651e830914fe2a54019880f020500ce26f8909006602242c841b381b220cc0c08b3f086229dc0e583690ade10545468835006220c418b880f0f9e29fc26f862d152a11d4416810385ae0c545de8b9d09220f44320864f18162cfc199826b062230ac55b831d16aa11644fb8b4917f60d0c5ae80db02062e340f382ef092606fc4bb852a8303203441a40d981b220b207ec33304f609aa06cc43114ee072c59f803104662adc1ff891f137608ac41a8369053630ac0228b55147a0c2453f83a3122211d44078bbd03c200c441a822b04660a6c4078bbd167e2d5455b843114ee0da40228a3d06120e8c48889f703960ffc23a8a7f1856016c48f8491173a03f413f84df042e06cc5458a9503020d0c17d8b550c9e302c59f89a310561d3c1278a29017a08e406c8b93076d0bee2188a7703962cfc0188233156e0ffc1b488350536011451e83090746244423a8b5513ee247c53f805b0456124407e84df042e06cc5458a9503020d0c5ce880f177a30ac3278c0b171a2fec06d41e190722e2c3a78539058628a401f80f7030e078440c8b91146903f65ce822b09220b5c018883504660a6c4078bbd167e2d5455b89a3086229dc1b48045147a0c241d1891113ee072c1ff84751856247c3278c0b06220c745fd82fb14ee268c2188a3d061229fc02d891f1376060433f8a9512ae2a2c4e689cb001206cc1ec80fc85f70d0c08180db01b22e3451482c383ee06c207ec38d01f90a6e3fc843114ee072c59f803104662adc1ff891f13760ccc11587530c9e302c41a836904f60e541398bfb134228f41848a7f0746244423a8b9d101e2ef4135883917161d3c0368539102e28a44a8803f104e03dc0c388fb132a281c611830707562ffc19b8ba117222d540f0426b91220d1c0494233906a0114418422b901a20d20f0cb3f16922d7453b89a306b620aa0c8c4410d4906064dd882d14ee268c41583230cfe09ac22c410381b607840eb40db967e20dc0c382fb03ad026641b88390e76197c3dd889b0d5e129c16e895d0d2901ee41b873b0eb61d741b089ef0bc9019e10b83950cad00c61f983b5105e20dc4158031106a133427f84dd036220e2018c837105620bc41a8103099a13fc0d8883905ae00c405b88cf105a19541b64031905a2cfc4d1843114ee0da45138321074620ac41b8835020620bc26684ff036220e416b83b5112208ac55b891104662d544fb813318562e340e5841508ea14e439b87430e8a2ef42a5862300f60fe43278c0b01720c44019827f0062137c14d83131012022410b8405106228f40c0840f0322036c10f861d1376272c4198a8b073e138c2fb8099017a2e4c03384530e9a0baa119c82b106e20d4081882f099a13fc0d8883905ae0ed4448822b0e8a0dbc188882c84570ed441a882f105620dc26684ff036220e424887fb0a96188c03d83f90f8610f43e884d509a2081c424837b0a4a0b0c32d82a50d1627bc11983fd045624a21dbcba108a6)))) (q (q (ReplayFast.packedGroup 6 0x23e04483f3006202240d381ab121220c44168015063d01be04483f1006210c453b81cb167e2adc1ff8831147a0c241b483a30b9a11d40d18a8b14fe2a545de8835011e302c3278b5513ee036c59f8831086228f41848031011229dc1b483a30b9a20d40d181a710ce023c5aa89f710661fe43278c0b072a0fc40e58ab707fe11d45458a7f152a2ef441582d7060a20b4199805b063e09cc188860106920c745ce80bf105e28a4000891f0296047c01f8b4906862fec41f868906ea2d74196806f079a23ec40b899508c6281c1668c2304722e4c5d080d281b720e45c5874f00da14e4088882f1452206448f803f17f620fc4a8832d104e2e442298995140e308c3a780310112068c5458833156e2ef441a8b3f04721d34069c33717fe0eac4068306817f00c443383f1106e20ac19989e9034620cc21e86230f86134441b86890f6203c2047c08907e200c44338831034620cc0d38835106e20ac047882f02961eec05f808907e200c40d38831073220b205fc839105a016c00a82a101b202e63dc8212811f0fc40368839073220b2044c835101a20ea040c2670e9100c6018883b101a20d203fc82f09fe133203ec83b0fee1d543f386c705bd01be4188bad175e0bd42b282f9013e0874111884480b302dc176404384ca20cc2d8828e806720c441985b10ff221dc43481e5044a05744164031906e20ac0188603008620d41f98033010201fa019c837105600c4301883507e601fc41b87650062010c282803306821e644188395105620d431083f30f761dd432a860305ae01bc013816d02d20fe4464807d04ca04fc4f5836106fe19dc02c8402810320ac3018765020a0fcc40684dc80ff2034448406f906e180c1f9830480671d944188837105600c40218835006623241f986170f76180c16b80b7105a19b43da83f90666016c081806e806720dc3dd8835119220ac02183f90eca20c4018860305ae14140b681690c420fcc3cc826511261dd41f386ef0caa009c3fd813f13d60d841bf84810d3e1ed410b882d00b6100c112843f006609cc33a404380861ebc41a880f101a00c41f98837105a03f441c87f30226034a021c753105600c441a804301b604bc41b87bb046a2fec16b8809100e23244078c2b0c420fcc03f883501b620341f984dc80ff302c1d98b55105a03844188a3d004e023c09f8ab7017202fc3a28b8d134610c44158711137603fc2ee8297167e0ffc41b8235123e193c3dd880f177a2024403880d0c42255c439855f122211d44fb85390112268c21889bb01fe177414b8b3f07fe255c439855f122211d429c882b0c4220dc2688a29010201fa044c6d906f6138c21c808910f609043d384e7040e13841cd8b9d02b5023e416821f0666023c17689ad048e1ed2070c7bb10561884350845113de12040b282088173087c18880b901c2137a097c8370f7608d416b88c907e602dc416866d0f6a040e16b80b7105a19b410c86a11062059c10f824681b720ac41b86030061010e41a882b006220dc11a8835006220341f980db00861d94448404380620fcc41a880f119220cc06d82d7106e1eec5fd882b137620b42f989a308622a2c1578b3f156e0ffc2d88bbd1012201c4068c2b0c42040c16d85110c5e20c451e891f00860c2409f85dd0ad2244423a812f006220d41f980db101a1372097c0bf07662e343888b550a72255c439850d01922d240c38a2916ba01542838951061a26540328b9109260476122811d0ca1040e41b87bb106616c405b86150cda040c1d987f90caa23141bd81330405036e4158603106d034e41586211072123c39d875f0f46054c118826880fb1ea403e409980aa0262020c8370f761fcc020407f973a036a015c2450055010641b873b0cbe0c6403f872b0ebe116c21982dd0cbe1fcc280850500820dea05fc8370cbe1fcc415873b091e1eec216834d0ea6157405f86c90bcd01ee41b865f0fe620ac39d848f0f76034c03d8771114e140425389ef0de20c64219849c822709ec1f8882b016e180c04983331059040e12888ce81a720dc415843903fa0902044c837011220aa064cb55167e20dc4d1882b0a1a2d240c38b5d00aa076c04cc95117220c3403289948013002418a876f07920d241e34089887222ac43d856080fb1d4c449817f12cd016602c843e80630fcc018406593b20b0202acb9d057d00c64158837013220e439d865f011201f40af807d011220ac01888350132203441b88390e76197c3dd882d0666040c13f80c906660f7c1ce8131043e016c00a805501a601943e081df058e290c39881848193052417282e109ae03241a0812f02ea26cc41087b900ae00d4453893503210326415883710721cec32f84d714ee268c18b8a7f14762adc3438bbd0d161a1413f834f06662fec5c58641185626ec3d380c908b20cac54a803f151a28a44be81b109fe044a064c43114ee072c59f83ff06d20c5c1d1891108ea14e43a78b9d102e2544415818711f626540648555106e1cec32f87bb06b218cc4be836108d613dc1368257135224d40dc865c81932a340b880c8820720d4044807d006220b41a7855510560264406883710721cec32f87bb02060b941c283d3104a1a820afc76500f620842618482829319b425780b90176057a064cb911742193c19b82cd17fe076416783fb06360ba204cc07d106a) (q (ReplayFast.packedGroup 6 0x52c01e8211029619ec0b04021816601d416c84ab00fa20e200fc019003e008403141338072084441d83f102c6266c33b813282c720ec03c82e3016601cc0e081cd0475057e253850f06f503de53b80f6829b06e42c18229029904fe09f88308173061c27180b9135505761e9875e82b719ac212415582321ff207bc7b301ee04720a9c7bd0269048e424813502461a720a6c1ff0d490526424892706f6145429d41478e5209520a2c25b106600cc24b85b2828720c42c981b90941029641c85130b161c2c48686ed07a6029209fc9c511e104a641983df025100e601c8000820703744188a3b0e36040a025c28502aa012a09ec2af052e17cc53b8368807300e441a4133833e12aa044ca07011104be407883482272d540f4406f928a01ba06bc3ed0726035a056ca3b022620c2044c089123602b4097413187422e745d0412f829e047e20983fa823b02a459f406584fa20c43e7837d068a00da015c8fb00560192089c82f144e1ad2057c7b3015e09240c9410d9716061c4918b8b107223ec15c83030c99040e27680da8147028c41740ff91f62654503883d00f60fec0a7836b010d028e21d80a281fb1d3c22940f7849205e405c828a81e311641a880da81c302642fc40db831e0366086863109e502e6124801b145d019647d80650e9e02e2069cbbd132a11dc168807b07f6053c0438bfb0591033654688330c820aba05fcbfb024a02fa064cc0b015502fe4a880be815302a405740678e9e019a05fc8fb132a02ae5fd864f015502f616480868177129c2cf814681732e343d940ad983e023a018c97d006102ae41382f2801329dc00481f8801b00340a2409f88620c2418b40998c5615ec0554093984a071a047cc250cf9022661181c6810f308c18740819802303a03dcc2b03b101de386881680df0f8c40b406787c62062004c00902790186004806e80b325f40a64055871e019a027c643039101260c188308013002423c4043801228f44ab84791062216449f80ac80831d7428c81d480671b0c4fd403181720d82013c49d119e26da004c0ff062d000601383f3004e00c4019882b106e20d400086030012021c1ac882d0d0601ec1998059008100ce0d18832804f18a441a4009906a1da441a8009004e155441580010c4220e401881a5105a00cc02181af035a165c4d680b70fba18dc4038555000220dc3a980e0808700cc4168835004e155441580010c4220e401881a5106618cc40787dd0666024c13e8277111d00ce1168834804f20d40008837105608d4018804f034620ac41a8839009e00c4013821904fa09dc4474027800220ac41a86210062069411e8835106618d43178049001220dc5aa882b000220c4013813f0ff2010c3a98031101a1eec5c689a3086228f418485dd052e2cfc55b83ff0136173423a85391376247c0198bbd0c4230ac0d28bfb07661c444ab847903d603245a4818714522d7402a85070926201c08e40498062013c4158835000220e44198033105a012411282db043209dc13e888e809320c41ce805b06a601dc0248015063d013e11688348067203c41a4009906a00244158837046a0002004c82b000220d43108081107200c40d283f1060a08f4112882d0b2e0224418800900b601dc1074009905620d4018800105ae09ec19983f10126018405d86770f72068431081a5060a08f41128831072a052c02d8455009e0574107809f10260de41c5800910620e544158001106a188401881a5106e0fc4182823d00b60334199827b05ae27a43d781d300660fc41cc40338ff209cc01983b30c0227743d58444801320cc4068008811320ac00088350c4200c42aa86da810308b441a406f81ee247c0fc4055971a0262000c835101e00c404481a3106620d40008045105600040378839006202240d1883510661d4c04081a50c6615541f9882d011e015205cc5190af1023e0d381ab121220dc3dd8839034620cc02d80151486036405c888e810320dc415882f00fe06c2037c031011200041f981a3106620d4022808905ae00c40d18833106a000431981ab034e06942aa8909105a1dbc00a875300ab1f3c2b14001806202240d18a8b106610c453b81cb167e2adc1ff8bbd106a0da44188a3d061229fc1d18a950b9a11d40378c2b011e302c3278b5513ee015404483f30001015641c8b8b0e9e0b0c29c8111105e28a448f80bd04722e443a68453101a0fcc1754001906a01bc41b808f105a0ccc04482d7167e20c42188a3d061200c453b8369074617345aa89f7034e06ac48481a310661fe43278c0b1856072c55b83ff08ea2a2c53f8a95110e2ef4415821913d223244068807101202fc48f8001066620dc41589e904321d4c3fc8031034a10f431181bd047a13443e882250c5e1384040866b0cce09cc15d821711aa145c2ea837b0ce607f410384e903a20bc41c3884707aa1db434040019452000401f8b49107e0cb402a834303ce2e343a78239172601944ec82ea80ab2cfc1968b55177a14e40888055172201944ca847717f60c3205fc809100e23243a988370f7620ac41783f9087a188c2b984d10fa21384103852506f61e9c152878e811f20c40188089034620cc0d581a7106a20ac484839d011e20b40c480150cd6223c1be83f30f72016c19988371072197c1ac873b0f7627ec0a184d708d601fc49a80d908b5) (ReplayFast.packedGroup 6 0x5dc5aa89f70226248c033895104ee09f44478001105a1b440588147110224240b3807900e620cc5ce8155027202443fc874f0bfa03fc17e8198805b02f403d4029826e302a005c75302ee1e54005401b800e06b41ff81770e9e2e74418803914ee000423a89f7017e044427188e71516006c1d7819e80171fb43af4007905a1d4c41a8555006a1f3c0bb8001000e20dc09784510d42182c13f86c9023e0aca003cb3f000e20d44078bbc800f2adc209883716aa001c51d8a77074a00a454688330c821acc488800b08460ad401a81a302ee1d3c5ce864f106a15543e7800111b21a8413f80b1066623cc5c5825d005a001c18b402d8216248c08988fb017e034c60580a102521ecc0eb858b0a2a03b43c5836501c500ae0bb858b0e9e01dc06f8180803f02840694007806a007c0228001105a02c40148833043e20d440388090ea60f441e783cb07a6104c0d187cf02ee137c4ff805b06660a54197883700be15344fd865f121618141d6815b0b9624341bd850901f216ac001800706f221141c682c6803f20b40148001003e08444198045106a15543e7882f067e09fc20980b113fe016c19980c501c5007e41a85550f9e00ac19f8413000220dc03780350072011441a87cf106e2d5459f8ab7005229dc0158059144e25641b4856f122227dc54688330c820a641ff84750aaa0cfc13f80010346007c0bb84130e9e2e745de864f17f6071c16b8b8b04ba00b402084e3181623ec0bf839d06aa034c0c480a113721ecc06e806880df1b4441640698216248a016cb6b0d3200b202cc035007201145aa8ab714ee00a454688330c820a6459f83ff02ee104c3a78b9d177a068c000801b08f6201402c8c0b00d20b5c5c580bf09c627dc0b4891080d3104c41a87cf106e00042aa833f0da220b2032c1a300f202cc17186ab037e07340ba4059834602341718192805720bc000847b007200a453b8a2912b20da42b78a8d1066190414c8035008a2adc48884230002068c00f864f17f605dc5ce874f106e2d5415a8b3f00560b5c17184ab171602344968c0b0b160102015c035008a2adc01c802914ee28a44ac83690ade244441a875316aa27dc54688330c820a6421182b50aaa1a840bb874f105e2ef45fd8413034600040c986d1181604144dc80dd021601bc491895100d200ac4ca80aa808b203c41a4041956e25641b4856f12222ef412e8951029e281c4ca88fb09c627dc59f403582ee01f441a402d96d61a5c05240298052077441a40298a3e1f3c0bb800103be20dc01481a5106a1554319802d0356068c44381a7085a12e42778091105a095c01a88350aaa20dc34586a0806b016440784130232242419980b106161534073828701de06cc06080c5018606ec01a828102de240a016c83703be1f3c3a981e48053078c41b81df0a3e1f3c0bb80010ea6197c0f281e7105e084441a85550c66220440488070c161a14209838108d616f4020811903b61fe402281eb038e06f42558065005211ec01685891206158c05d896901a20cec084882083d70004368882c83cf1d4c41b81df0f9e150c30581f71069079611788350aaa182a0f1c8370f9e09fc440883482ab20dc0bb87530f76197c44d88490ebe05543ba41df8a3e1f3c0bb87f90d9212640ef88350aaa18cc2df82ad0bd220b441a84df02ee000412b82b3023e000419980b1034607cc0f080e2823f121408f41e182ee00041598837018a030409c41df901e20d20edc3d10401006e124801b022d076621a829281f703ec419406983460e9c06f8b8b0492006c034410b90662a3408540b5944e20bc190803f016906064a8818082ef05dc349883483af18742b281e282ef20e441a817703170004209880f02f505de0bb800081f718cc07d41819362053a078c8310aaa0d72049c74b08e60042047c21103162462040cbfb01110046040809317f60b54047400d87e20004006801080e701cc000401187e2000416b83d100220602039c0b300e502d647380f08027004c16b83d107e2069c0c04065816a11ec032403d905e006401e41d5906e086c000411f906e08dc00040938126047a03dc07b023d074e3948426828b051441c415f82be20e2018c53f0061074613a800080c31d6450f4033806614cc41d400980c2002201bc285006d035e11080d68397152400041c9853a20da0b2c1a302ca0aaa09ec24d106d033609e80cc838f0b9423841c1874609c431c41bd800202c441641398ea604e2004ca3b1062255c004414f904e01ec043811f829e047a0d9c1a7095506c61728470835f0cec390830a835b28f441880390a69068651e8831007229dc1d2414f82ca053a099c165026505860b281608113059404440c982ca032207fc16501fd024e0b2809280f7059403d40d382ca034a055c165015502fe0b280be811b0594046419b82ca08ea0c9c16509e106460b28890830b0594412418382ca0f1a0c0c165133505fe0b286d482f305941e0417582ca0f0a0b8c165078905a621885c30ade0c5c1b4803914ed0596406883481432e743a784f88023003c00882850141058e0c684aa81df03bc41641358ea604d20b0c82d055627c20adc8390e0e1c020a8c92301ed052e418851f029616241cb87cb02b5052e2c9858f12d103be077886a80eb203c41a40638cf20de201bc151016a00da01ec7310422))) (q (ReplayFast.packedGroup 6 0xee27d8000805f072c416402b9072072c4164029805220e40e5882c8053000441a806d105e11ec407839504f620b4058805b05960ccc00e855b0366213c08081730551008e53b8a8b10662adc05a401d8002058c1654005805220c403a800507e220d4000827b106e00ac0d882d705c60b8441c865f105a02c419982b303a60c9c3dd802f02da056438581c9121a192c33883d3010a098c01d882f003a0174163838907260d9c216844d01f6068c0b0401d805220c413d802b00ea2ef41f88001173a007401182f704920b5c5c58b55167e2adc0d8802f039229dc51d83a5106e0c5c1d1891113ee138c47d89950382097423b80410aaa20d2020c839105a0ccc05881d30cbe24341e9816d0f3620bc513871b007e063c06c892303ae0b4409f8833030a302c5fd808880770e0c0ce402f80020fc413d802b05c60b84416802905ae20e40588075065e0acc0d88005005e01041c4839306f6000419383f1106e0ccc13d80b103a6197c41888350aaa1eec0dc80f1006a20cc0ce838103aa00ea020c005005220c4015883705ae20e441683f1066609ec00080b103a600bc1bd807505660c9c19781b1106a0b1c02e80570956156c1c087bb0aaa00d44d9837301e207541ba883301ae00ee1088115139e070c004808503f500d641b865f07d220c441780e9124e10ec0a186250c3611a431b86b908221af4258870908fd00be014827b105a0ccc01582e105c620d441885550ea61f3c082805504a60b1c13c805d025a161c07a882e805b20bc29f882f0c3e03a2015c00100ea0b2c4164029857a20b2013ca7701b6054200fc8370e52197c3e181f7048600ea00ac215042204ac417400b82d620bc05180e9042a2522004c1bb110e0712003c177085a001c005837f08261a4c40780090c9e007c4168001106220bc4198bfb156e068401c8a7708020e8c4888b55021617040d1847b04e20ad41088bbd002a016c083821f1816045459f8049173a07bc491802a803f20b40058693156e001c0048401106200e453b882f123e28a451e8177007e036c3a7800108f6068413883a312220ad45aa864f101e0dfc01780151716302c59f803517f600a2004c007106200040208009012220b410f83ba8013002c3498ab7000e06b40d08831007204ec004897d0ade24442108a8d0082068c0bb874f173a203c5de841314ee28f4000882d137607d4058821f0666016c14a809902f6106459f810b171611d40c3803511f6193c0698b550142248c3d980f712ee092427680f3022e289a004c693000200245c5818b016220b2004cb55001605dc09d8141004e269455b8007034220c401c8a77147a027c1d18911008219043a78b9d001223ec0f48459003e00b4000401f9376010a004c1770e9e001c418803914ee002c55b81a1147a04ec0a08027134a027c0e08b9d04ba193c0208641101e2ef4209800101a602840048459137600b4021400996aa002c0bb813b0282009c4d2800903da010400388310002047400f89b90162087c199805b167e248c3d980eb0a25007e00581770276050401389a5000e28f400083290002007c499882c803f002c55b8007106200e40208641140629dc0d08a3d027605040bb8027134a027c0e083a3122200040278a8d105a02c400f402d926620b2004c693156e001c0d08831007229dc51e809f0746244413880410c8205dc3a78b9d101e2ef42098001016e20b44dd83291266002404b801f151a0a44501817b17162cfc12e80a9022603f4050864f01a5007e0bb874f173a203c3498413005a2e2c12e86930826203c416802d171601040038831043e00e40d181770e9e2e745de80010666016c1dd8419167e073c0c381e111f609fc13e8995101e2ef4005837f0ea6007c440404180161a4c55b8007034220c401c8a77147a05dc4198359134a027c1d189111516239c138874f173a203c5de8413000220b44dd8329052224cc058800902f62cfc0458097171602e401a88fb132a11dc5aa892301ee028432782d100f6021c5fd82c8805320b4418891f06fe00e40bb8001177a00bc4a88b8b029e00a44b14015802a04dc1ab402983d220c401c8a3d01fa00a408e402f810600ba01ac187024900b60bd800080530d64180401f82ee2fec3278951059a01ec0438a07181611f40ae808c8017104c005401b90660d844be84fc8017001c418803914ee068451e817700021a4c4078809100e2ef455b882d137624cc0588099074609c4488817b167e2e2c23a864f16aa00d41718b9d0e9e097400f8bfb171605dc3a78007034220c401c8a77147a26ec04c83a3122209c459f8475173a09744a8864f00160004416893307020d844f7802d000e20c401c81a7034229dc1d189110052006a016c82f144e0a2412782e709da2694399800900e204341808995023a0b34050802c803f12ac083837d105e289c1b0828903ee01fc4198a8d0216269432083a912460434057801e806b1a4c4078ab7000e0684418803914ee28f44dd8099074624444168001167e2d544fb87bb17f609c423a80b102f62e2c1998bbd02ee1b440a3854d0d9a00d41738361070207dc0b38832806b20bc514891f042213b406d81131246019c4a88035070204dc1b080c908662654180811d01f900d65fd8ab7000e0684418803914ee28f44dd8099074624441388b3f08ea) (q (ReplayFast.packedGroup 6 0x197c00c885b00ca0f4c31e40198016000c1f8882f08860dc40c1401384f6002c0018835091620e40d1800c8023065c2818148801f203c41a400b80220d241a58765001e20e400580030346001441a8001007220dc036865f105e11ec108813306ae0f4c0108079007a018a005c83100220d2c005882f00ea0074416400b80220d2c0058075003a20b2005c0110006006c0088765001e20e41f8815304f620d429f80130006068c1a58001069221c4002837d004a199400c83d3106e20e432f87c3028e082c24e800a8033000c0028011069600041a4887104f60094332837d0eca003c41c83f102a62adc09e8a7714760e94513895905460e8c4888271106a14fc38d80130346193c1a08c0b17f61d3c5c58b9d03360fac3fd8837167e197c3e1814700a611d44de869d064a028c091825d0fe21e4c01f80db030e23ec2318827003e1b0c36286c9177a00c44ca8018803f20e4253815f0ce20cec13182610a9a0cd4256401b83a220b2005c60501aa243400584a680332a345aa8089004e0282009c003034600441a58001069221c400788390ab60ebc0098003000a20d400080390096045c00c4013906220dc001800500220d2c000834910e2156c1718283004a199400788390cbe0df41d783b10362068c3b283f1106a004c00d800f107200442ad8001027a20bc0c6882c8037045c1f5882f06621f0c20e80a308be0e2c4168333013a074c3fc85510c9619a401840138aaa20d2008c00104f620b441a880f05660c9c16583f101620cbc0088753105a000400181f5106a203c41b87bb001e20e432f827b056606541f880b1066600cc009838910fa0dd4093882f00da152c09e8289002a129c23f86ed07a605e409187fb047e043a008c3f10006059441680d706660004058801303ea00140084015906e197c0ca815902d606e401a40138346000a008c84502c2039402b8379024212aa007c2d700060fc4007834907a2060a007c011001e004a008c3f10002011c40788348007000c41883f1106a00040088075002a06ac0d3806d105e041c416401596aa000c4188011106a01b401c8bfb00ea2ef43a7801517162e7455b81ad167e0ffc0d084010136244423a825d12a229dc54588e7106e27dc08888fb132a006c0008039106a01b4417821100ea2e745fd848b002a2e2c5de8005156e04dc08081151816023c3278753104e28bc1bc808908b201ac49183d31216075a00dc0031062004441a806d105e01d400e882c803301b4417401587e200040c8834b069201d402340119072072c416400390661fe401b83f104f6000c4178075105a00743e7811500020acc0ca8837059626cc19980b1042220d415688330a3e00bc01580290c660a7c3dd814513ba05342cc86670aa60dec0be8407009a06dc0d486e0800720dc4198029005600dc41a882d04f60fc400080b1066614fc28f802f0c66074c00187cf0f7e16242b382c5028a249a001c833005200ac01b8835105a2a2c4dd857b019a2adc51d80e10c56026c48884230666000405889330e36302c0178b8b0e9e2e743198005144e000c3938bbd167e11d412e80110c1a008a008c02b005e00a4416800100061c9c13d82b307e20ccc05881d3006620d429f82ad1066147c31980110b1e164c25388f100ba06d40f88227097e12f406384c701ce1bb40488653003500462508589036a1e7c2b6857703e210f413740038006203c41a4003805600a401b89bb147618ac605802f17160014001874f173a2a2c4dd857b019a2adc070809b1222108c4168001167e11d412e8bbd144e0ccc05889330e3620d441986330c1e008a001c02b0e9e00bc5c58b9d151626ec2bd80cd156e00a451d80e10c56026c4888423105a000459f847504ba09ec1598bbd002a289c1f883330162074c4198037106a0ab400f82e105c600cc29f871b0a3e18cc00285110c0e29dc2de80ad0206061c47d899508ee00ec0cc80110006006402880ef099e025412f8259072e163c25386fd049619a416981d90035004653b8001105a24cc4dd8c0b0e9e2e7455b8a2f040a280c05480a1119a20f400884730e96105c4d280cb019e04e201dc74f173a2adc51d89bb01c218ac04d8911030e23ec545857b019a108c23a825d132a11dc53b882d066600040588933181620cc04885d31546280c05480a1119a20f400884730e96105c4d280c701ce017447840238c3e188c2778a77004626941808091030e02a407788fb026202845178477119a105c41e8092802b289c4198029005600dc41a82ad105a007c54589bb0af6033455b8a3b01c218ac04d891108460ccc000853f0e36302c0178b8b0e9e2e743198005034a221c0d9811b09de178400a88750c4a186c0488301004615ac04b849f0226097447d811d026211dc01d82ff01822ef405380a118360b44040403b84f60fc400080b1066600cc41a853f0c660acc0d7880b0295007e0008835003e0b2a01bc02b106a20cc1568037105e010401d801e808320cc01b882f106a0ab42aa804106fa010c015842d106d010e1b0897d00c10106416802b07e220dc13d81bd0666074c01b8029105e1efc41a8555005e12ac1c0842d105e20d415688330a3e18cc1b08435008201744784041826a197c0a2894a806f20d41c7802904f620cc000807501e2017401b803b095603d41b188f70561) (ReplayFast.packedGroup 4 0x41a8693000220dc00388348003006416b88390362005c417800d001e004c418827b0016055c0018005106a000441681f5056620dc3e1801500120f4c3f98338801320e432f8195105e002c0ab8835000211fc0ad890d0dce129c01680e9010a004410a80088033003c00082cb1059005e0058001001e26cc165882c801b0464007827b0006068c0068839002e20dc3f9865f0f7626f200bc753003e005c007827b0006068c0068839001620d44d9882f0c46006408c8003030a0f5c41b40199816193c007827b0006068c00688390e9e2e2c5ce8ab714ee004c51d83a5001626cc5138959106220bc38d86bf07462444138803f01b6025c12e811311f62ef44ca8477104e2fec044801b0141005e007827b0006068c0068839001604641f8801702e206144d9882f07ae20da00bc119002e0d24170801c802f006455b8a77001e004c51d83a5001626cc5138959106220bc38d86bf074624441388c0b0c9e09ec00181a3001a20e43a78b8b02322ef45ce815717f620dc00b803f01b6025c089825d11f625444ca88270112006c050401f823200641a4801d801e0fc413d80030346003441c844f0c7a20da00dc301023900661f8800f04f6000400580030346003441c8119106e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008a000804000000000004000000000000010084090000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008a000804000000000004000000000000010084090000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008a000804000000000004000000000000010084090000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 76, 79, 86, 91, 100, 158, 206, 215, 229, 231, 235, 251] 0x80008a000804000000000004000000000000010084090000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
