import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c23746689d)) (.fork (leaf 0xee1a433827) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xbdd742e6)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x5)) (.fork (leaf 0x19224444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf5de4258)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xdc5b124a)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xf61ac2d84b)) (.fork (leaf 0x13e2744d88b) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x134838)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xda1ac3284d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x121892)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xde13c1780f)) (.fork (leaf 0x1a626c49883) (leaf 0x151872))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x102dfe3fa)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1468dc))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe6dc638a)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1de3ac678cb)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11ae2e26e)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 3 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 15 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 30 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1d21e434867) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11f80e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19e2444788b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12f82e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfa1d432835) (leaf 0x148689288))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12781e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba3544e895)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x114621440)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3ac7186b)) (.fork (leaf 0xde19c2782f) (leaf 0x141852))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd4da2246)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x109e0c264)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1021fc3d86f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xeddd4254)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb4d62234)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x122e3e272)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21a433865) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x11e80c)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x6704e)) (.fork (leaf 0x15626c45883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12e8ac)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1161ef)) (.fork (leaf 0xfa1d439835) (leaf 0x145683286))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdf5b724c)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xee1cc33863)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11161b434)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1da1b43284d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xd0d9a244)) (leaf 0x17e2e45b8b3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x14227c1081f)) (.fork (leaf 0x1aa2744c895) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x102159) (leaf 0x105e04406)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe9dcc252)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb0d5a2b2)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11ee36270)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 2 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 31 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x120810)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x15222414809)) (.fork (leaf 0x16224447889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xffdf83ee)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xee1cc33837) (leaf 0x1458da))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe45c124e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x17e2ec5b8b3)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x10c15f) (leaf 0x11762726c)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61d439853) (leaf 0x142854))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd85a9248)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x20230440841)) (.fork (leaf 0x1b22644b889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x10ce12266)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x12622c41803) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf1ddc256)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xb8d6a236)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x126645274)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12c651278))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xbfd782ee)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x4e01c)) (.fork (leaf 0x11e23445883) (leaf 0x14c868))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf7de825a)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1438d6))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdd5b324a)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xf61cc2d853)) (.fork (leaf 0x1b62744d893) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x110619430)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21b43282d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xced96242)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xea1541a815)) (.fork (leaf 0x1aa2744a893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x131832)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe7dc838e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3cc6b8d3)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xe619431843) (leaf 0x138840)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61b43584b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc758723e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x14620c11803)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xfedf63ea)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ea1d432835) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe2dbe37a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x17e2ec4f89b)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x115623444)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d638c5586b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xd65a5348)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x10ae0e264)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1021fc3b83f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x12b8a6)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xb6d66234)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x124e42274)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d21a433865) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc357f2fc)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2744688b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfbdf025c)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3cc71873)) (.fork (leaf 0xea1cc2a835) (leaf 0x146685286))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe05b924c)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc4087f)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11361f26a)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3ac7186b)) (.fork (leaf 0xde1ac3382f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1aa2d44a815) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1328b4)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x12a824)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb2d5e2ba)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1398c2)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xcad8e240)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x13a2340e80d)) (.fork (leaf 0x16228448889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x101dfc260)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021e43b869) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3946a8c5)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x118e2a26c)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1e61cc31833) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12581a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xde19c27847)) (.fork (leaf 0x1b22844c889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x10de14266)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023fc60881)) (.fork (leaf 0x18624c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf3de0258)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbbd702de)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x128649276)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3546689d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11d88a)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x7)) (.fork (leaf 0x19226444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12d8aa)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdcdb224a)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xba16c2a853)) (.fork (leaf 0x1b627c4e89b) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10fe18268)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea39462865)) (.fork (leaf 0xfa1b43582d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xcdd94242)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xba1540e815)) (.fork (leaf 0x16a2644a893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x103e00260)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xe75c738c)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1b235c6a8d3)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11be3026e)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 30 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc658523e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x11620c05803)) (.fork (leaf 0x19e27c4788b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfe5f525e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xea1942a835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe25bd24e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee35c5b897)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x114e22442)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1021c43786d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd5da4246)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x720dc1a833)) (.fork (leaf 0x16e27c4b893) (leaf 0x15587a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x10a60d264)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f63cc758db)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xeedd63aa)) (leaf 0x38c398670c818e30843046))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb5d64234)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x13a844)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 17 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xd219c32849) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc2d7e23c)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x6b056)) (.fork (leaf 0x13a2444688b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfb5ef25c)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x2023c4778d1)) (.fork (leaf 0xea1cc32835) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdfdb824c)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023e440879)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x111e1c436)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de3b47586b)) (.fork (leaf 0xe21bc3382f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd1d9c244)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xda19416825)) (.fork (leaf 0x1aa2d44e895) (leaf 0x153876))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x106e06262)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee35c5b877)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xeadce252)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb1d5c2b6)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xda19431845) (leaf 0x11fe38270)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc9d8c240)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14224446889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x130830)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x128820)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f63cc5d8b3)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x117e2826c)) (leaf 0x1b235c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xee1cc29833) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd95ab248)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xda19426845)) (.fork (leaf 0x1b22644a889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x10d613266)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x18622c41803) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12c828)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb9d6c236)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13b846)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc0d7a2f2)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x5702e)) (.fork (leaf 0x13623c45883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf8dea25a)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xf21d439835) (leaf 0x144e82286))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12689c)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xd219c32863)) (.fork (leaf 0x1b62744d88b) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x110e1a432)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfa1b43282d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x122814)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a25449815) (leaf 0x152874))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x105603262)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xf61cc3585b) (leaf 0x1478de))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1298a2)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3cc728e3)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11de34270)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 4 6 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 31 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xc7d8830e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12222408809)) (.fork (leaf 0x12223c46889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xff5f73ec)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf21dc33837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe35bf37c)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1722dc5a8b3)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1368bc)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x124898)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x185703604))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x133836)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1021fc3783f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf0dda256)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xb7d68236)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x125643484)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1d21c434867) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xc4581300)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2744680d) (leaf 0x168eca592))) (.fork (.fork (leaf 0xb615429843) (leaf 0xfc5f13e0)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21d432835) (leaf 0x144858))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe0dba24c)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be33c4f88f)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x113e2043e)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f63b47586b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x123896)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2644b893) (leaf 0x154878))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x10960b264)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1021f43d83d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xecdd2254)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x11a804)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x121e3c272)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea39471865)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xcbd9031e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x340580a012223846010) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1025fd3f8)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021e43b839) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe65c5388)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1a233c668cb)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1378be)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xca15424845) (leaf 0xdbdb024a)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xba16c2684b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x10e615266)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023c470881)) (.fork (leaf 0x13224444809) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf4de2258)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xbcd722e2)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x12964b276)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xee19c23827) (leaf 0x13c848))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11d80a)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x85)) (.fork (leaf 0x15226444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12d82a)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xdc5b1360)) (leaf 0x3703e0600b91682a04c038))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x17627c4e89b) (leaf 0x2b5))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1348b8)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3b472865)) (.fork (leaf 0xda1ac3282d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xcd593242)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x7a0d40e815)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1035ff3fc)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe75c7250)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f63ac6d8cb)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11b62f26e)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 12 5 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 15 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 30 5 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xe21a432829) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11f88e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19e27c4888f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12f8ae)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfa1d42a835) (leaf 0x148689510))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12789e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1be35c4f897)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x114e2226a)) (leaf 0x1ea35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x109e0c416)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1021fc3d85f) (leaf 0x149862))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xee5d53a8)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb5563234)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xd219422825) (leaf 0x12363f272)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21a433865) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x11e88c)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x6a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfadee25c)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x2023c4778ed)) (.fork (leaf 0xea1cc32855) (leaf 0x145683504))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdf5b736c)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023c440871)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x111e1c268)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f63bc768eb)) (.fork (leaf 0xfa1b42682d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xd159b244)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2d44c895) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x106605262)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1f61ec3985b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xea5cd252)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb155b2b4)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x11f637270)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x120890)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x19222424809)) (.fork (leaf 0x1a224447889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1005f93f0)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ee1dc39867) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe45c1380)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3cc5b8b3)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x11762744c)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xee1cc31853) (leaf 0x1428d4))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd8daa248)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xba15426845)) (.fork (leaf 0x1722644a889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x10ce12422)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023fc778bf)) (.fork (leaf 0x14622c41803) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf25dd256)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb956b236)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x126e46274)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3746689d)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x102139) (leaf 0xc05792f0)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x4f01e)) (.fork (leaf 0x13623445883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf85e925a)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf21d439865) (leaf 0x144681286))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12681c)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x20238440861)) (.fork (leaf 0x1762744d88b) (leaf 0x2bd))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x110e1a268)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e23a4728a9)) (.fork (leaf 0xe21b42682d) (leaf 0x140850))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xcf597242)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23dc798b7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x14785e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x129822)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1da3ac728e3)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe619431823) (leaf 0x1388c0)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(prev h 4 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1d61bc35863) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc758730c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x18620c21803)) (.fork (leaf 0x11518f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xff5f725e)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23d4798e5)) (.fork (leaf 0xf21dc39867) (leaf 0x14968b514))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe35bf24e)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f63ac5d8ab)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x13683c)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f63ac6586b)) (.fork (leaf 0xf61dc3a873) (leaf 0x13e675282))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x124818)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x10ae0e41a)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1021fc3785f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xf05d9256)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x11b806)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x125643274)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 33 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21a433849) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc3d802fe)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x610a212422843084)) (.fork (leaf 0x19a2744888d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xfbdf03de)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3cc69873)) (.fork (leaf 0xf21d432855) (leaf 0x146685508))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe05b9370)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ba3344e88d)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x113e2026a)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f63b4758ab)) (.fork (leaf 0xde1ac2782f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x10ca17) (leaf 0x123816)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xde19c17827)) (.fork (leaf 0x13e2644b893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x108e0a264)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x102a03) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12a8a4)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xb355f2bc)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12163b272)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da39471865)) (.fork (leaf 0x1d61ac2582b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xcb58f240)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xda1341680d)) (.fork (leaf 0x1a228448889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1025fd260)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021e43b859) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xe65c5250)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be35c678c7)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13783e)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1e61cc29833) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdb5af24a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22e44c889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10de14426)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023e470881)) (.fork (leaf 0x18628c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf45e1258)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xbc5712e0)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x128e4a276)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 3 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3546685d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbf57723a)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x87)) (.fork (leaf 0x1922a444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf75e725a)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x143856))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdcdb2362)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762744d893) (leaf 0x2b9))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x110619268)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea39452865)) (.fork (leaf 0xda1ac2682d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xce595242)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x13a2540e815)) (.fork (leaf 0x16a2744a893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x103e003fe)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe7dc8250)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3cc6a8d3)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11c63126e)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 15 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 30 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x116a2b)) (.fork (leaf 0x1d61b435863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc6d8623e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x12620c09803)) (.fork (leaf 0x19e27c4780f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xfedf625e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ea1d432855) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x14227c4e89b)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x11562326a)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1021c437831) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd5da4346)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x10a60d418)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1021fc3b85f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x12b826)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xb6565234)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x13a8c4)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 18 0 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xd219c32829) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xc357f23c)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x79072)) (.fork (leaf 0x19a2444688b) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfb5ef3dc)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ea1d439865) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdfdb836e)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023f44087d)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1358ba)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3ac718ab)) (.fork (leaf 0xde1ac3384f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd259d338)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xea1941a825)) (.fork (leaf 0x1aa2744a815) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x107607262)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1f61ec3585b) (leaf 0x148860))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xeb5cf252)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb255d2b8)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x139842)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xca58d240)) (leaf 0x16e2cc51833))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xba1340e80d)) (.fork (leaf 0x1a224446889) (leaf 0x150870))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1308b0)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1288a0)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba354668c5)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11862926c)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e61dc39833) (leaf 0x14167b284))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd9dac248)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xea1942a845)) (.fork (leaf 0x1722844c889) (leaf 0x15787e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x10d613424)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023fc70881)) (.fork (leaf 0x14624c41803) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12c8a8)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xba56d236)) (leaf 0x340380600a113826048020)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13b8c6)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 2 7 (by decide))⟩,(low h 80 [78, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc157b2f4)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x6604c)) (.fork (leaf 0x15623c45883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf95eb25a)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0xfa1d439865) (leaf 0x144e82502))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xdedb624c)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xea1cc32863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x63e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11161b268)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1d239454869)) (.fork (leaf 0xda1942682d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x122894)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1422741081d)) (.fork (leaf 0x16a2744c895) (leaf 0x1528f4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x105e04262)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xf61cc3583b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe95cb252)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63cc758e3)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11e635270)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 4 7 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 31 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc8589310)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1322240c809)) (.fork (leaf 0x14224447889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xb215429845) (leaf 0xffdf825e)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfe1dc39867) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe3dc037e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0x10115f) (leaf 0x116e2626c)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd7da8248)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422644b889) (leaf 0x15687c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x10c611266)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10ea1b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf15db256)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb8569236)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x125e44274)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(bitC h 46 0 0 (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21a433849) (leaf 0x13e84c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc4d82302)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x640a813024043084)) (.fork (leaf 0x13e2444788b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfcdf225c)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfa1d432855) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe0dba372)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x17a2d44e895)) (leaf 0x1ba2f44e89b)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11462126a)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de3ac718ab)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x620bc1682b)) (.fork (leaf 0x16e27c4c897) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x10960b414)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xed5d3254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xb4561234)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12263d272)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 78 [77, 94, 110] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca38c62865)) (.fork (leaf 0xe21b43582d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x121812)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x13625449883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x102dfe260)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1021e42c839) (leaf 0x14685c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe6dc6250)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1da3ac668cb)) (leaf 0x17e27c4d81f)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11a62d26e)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14267d284))) (.fork (.fork (leaf 0xca15426845) (leaf 0xdbdb035e)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xbe16c2784b)) (.fork (leaf 0x13e2744d893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10e615428)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x20238460881)) (.fork (leaf 0x15224444809) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf55e3258)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xbd5732e4)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x129e4c276)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 15 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10844894467904a2452232c3bb084d1176243896908f9088e1118967043d10e639a872f0e4510de2bf8542886b1264241442789620ea2210c33712ee0ce220fc90d08b605ea20ec875139e21ca20dcd090832342a208c90f0e4226f438f42179aba085c6af43fd87fa242a1efc78d07bd0ffe46f88f487fb17144d385c687ef06640fd43e58c7218d40f643b7876e24221f1c1b3043d0f7e3c581ec8303060448643d5834e08821e0c7550eae248a1dbc5b3134e16c21dac19703f50ece1f7897707e10ea60d083a8865f0cbc48943a9892a12121d2c6fb10e50bd648882f512f20bc217ac2f512210e5e2b6891486d7093411443678d9a1c821b1c91103f60d5436f874e810f021c2ac8912811f0fac1f9808f082a07ba1b0c7c503ba1f2a1aec8d10cad0d6e08d840482f705ec48643599212020c11880b686ab1d643a981fa869316dc4844347896211f2193c7d5064d0d061c5837106630ca419581e8865f0c443d783278fb207ea190c5bb12110c6e25884b30cb90c6606980d503dd0c5e3b9877703d90c563a689108623244c3d581df0f5d0c36190831d03d10bae484839305d301dc05942e7864e0c940f442e585f60c040f742e39afe363a134c26917c50b861348be085bf09a45ef42dd84d22f7216dc26917b5087610e8b0085ab087457f42c7843a2bf2162c21d15f50b0e10e8af8846708cc57942c184662bc2151c23315dd0a861198aec853f08cc575423984722b5a14ec23915a90a6e11c8ad2853308e4568429784722b3a14ac00b158d09961328a7485270994539429184ca29c2143c26514dd08ee11d8a5484af095c522428184ae290a12ec25d146d08de12e8a34845b289c1168237143109ce1168a1484df0e0c1b8426d8bc2178c491426b8192242a134cbd700022f62133c6650cce19a433581fb0ece1dac491417782ee243212fc07700dd094641a883703d9092e5268a4f0113155c044891284732b2c1028acc84672b9c574811d823a24320a1cb0302862c1210ecaf5041e2bda10dcab7156a2a2c4a78a8c801729e4005826304ca2ac410d8a6514ea2a14005826504762ac410d8ab315322a6c5458a8d150229cc1338a6284372a8c5508a5b129a2972005c26904d6099453b826314d2097c52c82571496094410e82330472092c10d800b1b1a362c4ed400b801627a210dc21b13ed092e1258a00847308e450742338466287a10ec21d145d09461288a3c84d729e4544426984ca098c11d8a9d153e2a2c5468a79150a29d4533826794aa29344a38a4e845b08b450181fd140908b61168a0684cb29ac1068a6c84c708ec12f8a568477098c132823b046e08b45148a2b1446285c50c8a13140e0494502426584ba28e2131c257148d097e12f825d04a228ea12fc2571491097651880031465095e51f82011481094610e823b14590876119821d143908ce11c8233141908e6125823913fd092e12582511b1636244ec42518016279a125c21b13e908ee10e823714350876119821d141508ce11c823313f908e611c823b1b12361c4eb423b8016279211cc21b13e508de10e822d14110876119821d13f508ce11982371b0e36144ea42378016278a119c21b13e108b610e89f9045a08cc6c18d8113a108ce00589de845b086c4f6421d843a08b46c28d8313a508b600589e0843b27bc10dc90513d5002e48089dc801300244cc800a843300244cb800a842f00244ca800a842b00244c9800a842300244c5800a800f00244b8800a800b00144998006841f00144988006841b00144978006800700144968006800300044958002840b0004494800284030004493800283fb0004492800283f7241c481891e83df2414480891c83db240c483891a83d32404482891883cf225400541e58de6001a0f1c6f1000d077e377800683bb1bb400341db8d8a000a0ecc617000d070630a8006837b184c003419f8c22001a0cec5ff000506662bd8006832f15e400341958aee001a0c9c575000d06462b78006831f150400141758a7e000a0b9c53b000d05b629c800682b714dc00341598a6a001a0abc533000d05462988006825f14bc003412d8a5a001a095c50f000504a62868002824f142c00141258a12000a091c0070a0e0012090c0070a0a001208fc0070a06001208ac0070a020012089c00709fe0012087c00709fa0012083c00309f6000207bc00309f2000207ac00309ee0002079c00309ea0002074c00309e20002073c4eb00110396274800881c7139c00440e189ca002206fc4bf0011037625e8008819f119400440cb876a0022058c3b3001102b6151800481530a7c00240a7853a0012052c29b0009028e14c800481430a5c002409f852a001204ec2930009026e1488004813309740044097825a0012048c12b0009023e0948004811b049c002407f824a0012038c0a9000901b6053800480d70294002406981460012033c0a10009018e04f800480c3026c002405f8132001202ec0970009016e035800080b301a4000405780ce000202ac05f0009014e02e80048087016c002403380aa0012012c0530009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x14fc60742c78a763072162c2c5058e14d45ff42c78a7e3032162c53b18350a8e15182c50a6a2ff2162c53f18150a8e29d8c1885430a84151853517f50a8e29f8c08854314ec60b426984d20a842bf8bc6854315045ea429985c20a642bf8bc4853315045e9428785be0a1c2bf8bc2850f15045e8428185ba0a042bf8bc0850315045e7427384e60b1c12e8ae1054509ce0a18b0a8497092c16282a105322b7a125c143161108de143853104960a0411b82730a99168e41986070c56173a233ccc1071a32fa1d5c46712160eac48888211229140e117810903a913ee1c385a2874f140c1d384fa8a071f9c1ba40f9840a0efc07f80f88a0307cc08185030a0112ce24984b28767105c1d94271800209dc1de827087ff08140a2811701f1002600483fe8c23080421b460f8442258c1124131841e105c0888185020a04c2306c16312a60592240c485131212021b0c48712da1202106c361122902ae10680aa800f001c36143338666244a301c0010d8d180600286f489bf1d1c48842198432137a05bc0b7121116ce2d989088b6316c448445b58b6a24222bec20d0af917fe3d889128bfb1f1c48a45fb8f9e24522fcc7ad1225024e1cb8905012517de00082708beb1ebc489453d800614f22f9c729121d17c6393890e8bdf1d4448845eb8e9e24422f3c7491221178e3a589108bc3081407c4335866a244a19bc33712250cee19d891286730ce4489406f840201ba05dc0bb121102ce0598908816b02d448440b981722422165c2cb121d009e0fe802682fb05f448642c98592243a152c005054911a61078130842b0854234417982f22432032c00300c9173e102860084c3001c13042ef85de2442169c2d3121d0b46168890e8b9b1c7c48745cb8e42243a2e4c21911e1171e392890e85ef0bdc48842ed85da24422e2c7cb1229170e3e28914818f031c48545c18b96242a2a1c2010a8516fe2e7890a8b77171448545b98b9a242a277c5c712150a6e2e4890a85230024277425d85360a4455f8ac1156e2ad410d85b905222afc10d8ab5156e2b042ed8aa3154e2a4453c825c8b73242406d8aa1154e2a4453c825c85230a442dc85bb052229e412e8a9314f60a1c298824b050208dc2a68273142224e450945bb85222a345488a7904b916e65458a9114f209722dbc9090d4e15541a443c7878e07a22d7c877137e21ba2a6c54d1449125e24b8d528b57125c6a8429185222ab2125c24b14a114c62988a5e8b531c8c48745a392260e2c1c8890f0db21eca181cc4b060631322cfcb810cda2e0a2cbcc9d0fb6327a166c8191215028e48782cb01460b322c6c00503dd15fe5de8253177515ee5c78b8112de2e0a2bccc4b0eb63132167c2cf121d15de05989088aeb046c206452786621222027c04f0a4e242a2b9c9110e9e102c37189148a5f0d5429781fa8ae31344115417f82fe24322b7c37512fa0dba2b6c27f094a0faa2aec7d70fa6248a1f7c27b082a0fba1bcc37d07360de22acc56b06b9155e22d81390879094e12986bd1215144e0dd81b903d10e8e1d083a312160bce2b585c4852b243c0ac81730e3d098e17989108477186430d81ec847307f42894233921e1bec4418728843b312c1898c4c8017155c2ac821d0466095c5728239001629e411d8a81052a086c54a400b852a086c1318a99155e002c564455982862c3a2abcb11163d0a760a18b0c84af0a742ab8291155e095c1318a9a8aaf2b141488aab15422a8c5618ab712a22ad2148c257152e29e412ec22d14f9095e116823b150508b614885570ab2095c12e854d045915661258a528aaf14c4530454d8aae15344858a210a4e288a2abc911121a288c0288a208a9b28840278a228a832f240038bca8a7f300c0028c048a77304429d8c110566304a29dc90f0a76304415d8c128a77244437f8c128a7314e44858ccb074e333229ccccb08ce333229bcd2308a2349224bcd4f092e3532149cd6f043235c2132cd77001235e2131c23b150e0994298826314c908ee1498537049608ea29bc53114c5092e526824b121202145274535922a14d45fb828f17e914d64888bf50dc62fda299c3b9011d05ee4868189008205ea298ca5b072e2972297c6d30e5114b640187ff124514ae334866706a914a60f281fa8a4321dc4e088708a17142c28845158afe16040f645118e1e1c541b8450f8f52244a286c82d105e07b2285c6fb0716243a284c90b0b9213d4283c5d503f514162dc89088a0725240ea450183e6040c0eb44ff8e1a1c4c0f6404f809e243227ec415082e07ba21fc43f088a248227dc467121513e63b2876f03f513de48987af13721ec227ac90b0b9206442e244f38f56244a278c1f503dd13b604180b288a31144443890e876704141d944eb882e04141f844e9881e256c20444e78be617d449144e58b0a1faa271c7e50fc207ea270c7c912291376381872085e30bc448844c996762d3a0fccb8103f22e0a260c55f0cb912fe4ce85ce819b033448544bd8f66244a25dc7cf134a1f3225cc90d0302256c0bd44ad8ec212b225bcd37042a34e21f1c24907c512ce1e18486895b176441444a783f61b4c3d944a186e626141b7449f98de320a24dccd704223362236cd5908d90326485824d019110e621c890e88f3261c2424477878611fa237c91108b60bc210bc2171ac511b610b8d608843)) (q (ReplayFast.packedGroup 6 0xf401347e188b210f23cdc8830f351f7e48785f10be6147422881608c23159430847cf849a088a3e6c2790f911f2e28e813f004d1f2614685f6872b1f244068395121d1f2640489128f8f00bc0134751921e0d543a881fa812f025c0f746d5921e0d540fd86d50be51f1618481ee8f8312c42444009919e00223dfc91511a215ac2e147bd81061e8a260ccff1a19092e5c08677170508b61aa852b0981086e116821b04951eee1498039046d1ed662a87b3985230fa3d8c1350f551ebe05b804301651eb659a818d166d1eae0f786b300621ba20ccc19912291026204897908191ea63ec85610b891e6e228879a8f4f0a7416a47a596b22d823d1c109039d1e8624a84888f3f20d43cc479d970219ec5c1479b82120fc20dec65d037a195a004c88d0011064e25e819309e51e6636686028bc7118c48641b185720ad40f441af835e06c40f441a5834606940f443159222178c4dd83148f2f148c2f1479599fa106c3428d011a1e1d2a3c9cbe5050a2f9a3c8c4fd08150e6665f839919811e3e5f2828317cd06662b185c5033219723b7c8d10ad615640de865c8ed319943b4476d8a9607b2043c0870aaa02ca3b5c90b049a031a3b4c66b12451d9e64a8ca88ecb0e84485475f80961b0a3aec159025a13ba3adc38b06e20ac415685128eaf0c9c2e245ef92220d540fd86df0bdd1d561c383708ea31b542e3474f9a02343a3a6cd2d08c634ba3a5c5390a62085c31e829d08da0b523a4c15702e613ba3a3c6e10d9e20b430147438cd207ea39fc24f12411cd61ba897f06e11cce2d489b70b8d1ca62a58542876b2454485856b0b8a08341da85c08e4f19a432e4233921e0d540fd86d504651c9633485630cb917ee48a832703f61b7c2fd4723870e0dd2112c21f12c20892390c517047109b6442826c8e3f07640e0865e853716fc4d1829a894f243c44186d902b7172c0ad85f2865f244c19783270aa6129a38ec51b0baa141238ac32703f61b4c2ff47119216174c2b085c08e17069c384c49908fd1bde22185568deb244c36c88c709e51bce2b385428de3222c43e8878836f243c2238037059506d60db81b50c811bbe41a8251047608e2376c1b30d491bae445887f10f103c6484803101e202d2374c16312aa05a2373c0a30d66058a372c51904711b6e124822a8d8f00ac27646c581fa045c2f0460d8d9e180a297c52f121d02260448908878f062401a860c878b0f141e344ed921208f4276456d8212113c13f856d131a0fa2361c02b026e009a082c10502cd0fe6486818b08aa08541fc817c8d83242411e807501651afe1e883cf03d11af6227810902bf057c4af81608d7705a4359c185031207ba357c08306651aae487827f089e0b2a352c249046a04d411546478b22150a1ccc399100e244a320c2bd057e07a231dc6e10c0518b631687f5072a244a316c7fb121d0a0e14186db121d18ae48480bb128a02d2075c90901d6185e03e80b68c2b31dc649461398ee32322bfcc5118cd15366128c3a8a833094620453b8a8214ea29fcb87173514de5c38ba085cf0b9c5b8453596ba2dc226dcb5d16ed0b0e1618b4e8287050c59644b7962a2cb2256c143164d0b6e58a8b2685430a042bf8c5285030a0429f8c3c850312b414082a105b62fb2256c535184d0a0625682810c762eca256c4370c562e7221bc3ad0c2e2e221d6c2e70c2a2dca173c2e70c262d7a173c2c30a9a2d42161c29f05862cf214fc143053e2ca212fc20100260b9c12f4143852e050c58b421190020844256435187560eb212dc78d0a8e08043168567086d025612d809485c7136c1a8420b89b6082a116c22d0c8d092e1168aa7049614dc55e4297845a0a5c1718aa8892f12dc24b45398a721902345cd071a251a166828d128d0733b467d468199da33e233fccbb05bd19f664c8cae8cf3326c6564675993232b2339cc6f190919c66238c5c8cdf312462e46639892317a32ac2c7186109a65d382688ca72ea4134465196fe2e4a326cb7d1725192e5bf8b948017002c5a3464980162d12323caa7052d08b6323822d14fd191e53d8a9284cb359c13242d59aca0992160cd671ad50a766b28d6a84af095c598427384ae2cba005c25700162cca12ec2731631095e323829d05aa0b0412e825715c5191e1398b1c8c8709cc58d42659ad2099210bcd5b042d125e6a584968c83352424b45ab9a8e16aa31ecd450b5512de69084b68a73347c25b45319a3614c2170cd1905c10b7e66482de85bb331c16e449b998a126c29c8cd08937126c66e457f987214fe29a8c22858f2fcc16342c597e20b12151cbef054514ee5f582a08a6b0b6c29d853f17d214d45fc453f8a7e301a29dc53b182909a65dc826885332edc14c4287976a0a1a2a0cbb105010b6e31d82db0a822ebc2bf8bbe8a8315045e6463b973218ae5c2861796de18565ad8613969a153659c82c3964a0a7e0a18b12852f2aec12541438a6e050c161829f15ba2ae414b414382862c1a29bcaa505c729ec5474237942608da149ca11046d09961718265052635d2132c2651af90b8e1718537052635ca29bc2651af512de25b8d350a6e34aa25bc4b71a7d14c62988d330a6e34a2298c4b71a790b861708d310a6e349a170c4b71a750b7e16f853919a90b7e24d8ce085bb0b7429c8cd285bb126c66f42c7858e0b7429a8c0085bb) (ReplayFast.packedGroup 6 0x1334480c31f0ea923fe2ef85e503f523f64b281cc90c3094c35b82228c5b2424118816286731b8429281ec813f15ac3f4409b8136027c19c40ad815a029c19c45f78fe218b443080a506650ba648482e903d10a2614485f686b712c41ad48fb8b2216540f648f9922201341d082ec8317062c0c3892091ef15242a148f5922a170c4e285fc91e707bc206808100c6228c02e80aa91e313540a5822a871b0e3448748ef845e069411046db83361b6a474c6b70b061702470c2530492197246fc8e704761adc2c186a091af20641d58372851f0a3c48a48cf8106073a2fcc6d70bf1229e11882208ca307544a481d68c9719443258b8117062de44b78b6c90a308c4341c1a70455119e2c8859504a10b7e08083fe85470b7c2334287850e0a8a12bc2571685119e4288682858f214467b42c5858a119c1638c32912f0b146174891858a30b216eccb905b9216e46a891487bb03dc44b43db87b60f7444847cd89aa08c40a586da863b0ad418e87cc90771dd442d46af92261294357479f8e061e7a3adc96d0eb51d1e38187468ddb134437646278c4e152c32346c582661b122bac4b10ae90d66484838706b1097e006825e903b011c4534325879e0c9223bc78708ed1cce41d891280132074004455b8e66243a2a2c6270ab6151432344b78c8612da30bc617121115ee310857a91971c6438b81ec91931b6444185ca918b04240e644bb8976245245fccb705b922f60a488b38096009a066c7751165012602480cc8b9323142e448b384a2216a457c1b30f81216e45d83cb8c46216a1e4c3c9079607a21b0c8d511a20d841dd457b8a9615ea340c3a106f50e661cc8680915b308461448a7826e1fba161c29f058613243d68b20913b227448a85971225013e027890c914b1fcc489405d80ba01840e94853994a126e4298cb509350326485804d0191228e034807103a5018e031806b03a5228635b86a0913f18c431781ec913b32741a68c9e913715ac48a48978a1a1b4430148959896260c62647898f122452449c81b0dff1fcc3f5458982d224ec0b345478b12151c310857a857704f409f81e8817302e448442b385760acc48886ff121d224627e888f839e019c0ea479596da167c5ba8b8a89e32424546879482d706240b5440d83e613c2202c31f09321222050c40501421032444c4b103421202443c7e9037a0ed2440c7830f0e07b22bdc7870ad2150a192c32504ea0a9c3e44533894a09f429944e1972215ec5b68b748497092c3ce81fa87ef06f432e83f709c121f64288cf490f7116c0bb486d8d5222242e4486992e60cda431c459080916762ce859b03d9218631687f1066d217e319885b91a222a242cc27d03dd215e35b865688df013423740898d4e15542d94085810a0222405c101039d200645c88a88e0324340be893d02fd183611e81ce80a71c04306402580a600940be426b84aa05da02fc26b00be031a2c9cc351222315462b857918421532283c90f006e112c165415b8be6056c0f181fa88ef164c37941638166018c05a40d98ba6141a03fc16100fe058a046c1cf011a074a06bc0d701b22482028c49308ed013e028804f12211ffe13d83e88fcf01ac03181cc8dc700bc09f8160851f1b8c14789108f2b086c14b87ff15411e3e24a87c08e9b1264199474b921a04440c2817c8cff200440589228bf3244c3f385f885270a4c3ca465585261d2a1ccc3990cfd0b8614982e089370e6424d46438e9a190a29dc4670a750a8e23382a2858b119c162425d88ce195211bc74d04b9050e11b874d0285095e3a6825685031d34233823705010b9e3a6823705cd0eb63a6823707590a8611b874d08ce0a8463344ad846e1d342564437846e1d3421b8b9a85871d3411b82c2853f1d3411b829e852f1d3411b829684371d3411b821a8a730a4c29c44978526125a298c2930a611a0e3c786828d031e3c34042dd87320b7216fc399197a0b7a429c78f19d121463c78cea908f161c2c581ec850b202c2e4428385060a14489484582c2014c0b34843828a05240f4484190fa220449140b9817224d405b483b8bf226dc2fa4839814a07ba35ec037047a1af2419c2ad056207a2418c2310c1d20a6489838708410bfe55b85db15690bf617e82ff1241209e40a87ea85ef0b9414582f6904b020c04284f29047242405a894301711ea63d489149043242401b839309d91ef625287bc902f0c0c61f87bb983e30a23c9c6690abe196a31bc62f0c6e192611884d10c1d09ce441887880171d34324800b0f5a2c82005c27300151e3e67183d319c91d3656c810b15b50a4e3a6890c846f1e3c11b87bb12121474149478f921e0a4c01d823688cf1e3c3c989128733330465f839508ce0e644874395872a242238ac715122520462c985650a85203e02f805d016d13e60a0845708790bd61aa84f905e920360848160807f04fc3f74029807e00a40134809829605344384105830a0412363c9090d8e0692231c46308b221e23ffcab701b62ad23fec38706f505d60ba812703d905be3f7802b02de1ba23fdc8e5105622a23fac8d111aa121a3f7c02b004d05b60a8816d09dd049609381250b751fa62e0812f0b751c9e48485d50a361c744cf85b48bb3157c39345d78bae1764491471d8e3a24223f3c9a109791f9648581fb0a4614223f1c90b0ba6157c2e0403d8052))) (q (q (ReplayFast.packedGroup 6 0x1ab4142487f90661f1a282c0d90a2a14121f9c3f312aa0fb2247c4a9092613ca121c44d091e090a1c7c24d0455090e1c7824304311d4e36987530be11e6630c823b128e1e62273c87f09cd27ce15d822080b3016405949e790ee279c43749f191da1c3c43749ef858e34024e1c9c30b6527961548910912b2c444868b230f5a27922c9c9ad112a164a4f6cc3f05ad2656437887308a2265224ec1a50455104e24e841307d926364c681f9171509ce47385e3105609cc37d891893d700ac0f449858a1a254a234c0371309080e10184688fc720d41f2854904a112fe5d1829889231f8c06c84be8713130c1c4849093430eec27e89a083ab04240ea4919923224324f4c23b0a1a21da165cb3f08590b2616482ca90df21cc4e5886e932b0eec4ca453f8a7e14ea408c44f1341152e2a5881085af31544d642c985ae0b224f3c2b308a2273a278c23704ae10c45b384e1113e2d8c27889e585b613224f1c1ab035a07a2278c21b09e2152455149e1807200dc2e548118c422042297c8050a5d254e43a89ab10f107460e8895303a5277e2648b6293bb066c28149db899214d24d7c55f135d0c266258309189926ce45b89b28b1308bc09a85888a7f2db4545890912162a843da82ff086e14fc2cf8b58931b2d8c5b6879516ea263249dc8b711510a1e5cf8286859f243c01a8301059d1ed6545890912162a8417f82e685a30b444874491847e12420b8c17104550b4e3da89ac85a30b4c49d82d08e9f1254084844f07920faa32ac68510fa1d3c32a49b5845e069c4da452f86aa14ba4ecc51b0b5124de11789368c03244419385ef03f60d544dd86d30c0108e647d81ed0a4a08e24e8c6d9110627424ebc7f10e0a1faa4eac33106dd189e0f685678ace189a4e9c303183d274630488488aff15342bf461f8c3e18840f647338fb21cca4e7c90f07160b2a308c3e50c212736485881f0ad617022f0c1010bc117ee48a881f0bf5271e36c850e91ef18c447b49c382b20d224dec1a90c6608bc11047b5986e24444878c2106061ed24dcc51308f926de27f863a91ef15a447b49b5849a15c2368c62f0c6213fc44f850d132518ee368882d0c75264e368863a8deb155437a45ab8a3a125e40286d90b9511b624b85ab08d903f60d580fc8fcb1dc44c947e38fc61f922a4c5490c2126ce36c84f2935f048408f80d90b7e26743f149a3970225c45c14977934616fa4bac8cb12d720643f540fd81fa1782384c31f0e1114be2ad851b0a5d224e472870f11250586282851d02c11e9e33486670e29122e29286e4890f122c255848688db085c23687a68c7b18f423644f194f213c2149c977058e0a4a161c96b14f20b0a32ac9770ca915fe4ba857e8ce725d4339449f92ea127a0a1ca7902850b9e53c896b05cd0eb653c896b075912b653c84ac886f29e44b58436843729e410d44c992d61322005c96b00162d5c5b5421792ee085a236c97708d926b64ba8c6a886325ac5aa442d92d62d4a215c97518d910962158425085e10c421687e11219269e402851d0b651bd640286f493271c3c4c949a1821212541fa499f897e17024ccc911103e148c2f745bd8b0603642de47438cce1d0a4cbc0ff0bc100be0178046932b042424a83ea93271fcc476858f104d1c46476858f0d410a864858583103e1c443f241b7921e0e2c0db428192d625d453c82810afe25e4150498f83f22db24c6cb8d16b214d229bc537050d262e01b898781fe261622781609307220c4158870806700cc02a84b8821b20ac13940fb821a03ec2f0497d921e113c1644925821224924bccc35112a30da4bbcd5510b6355a4bacc6112ea318448a877918c525d6489832318c513865bd84e092e7047442d840888df11bc48843218692266c19047658b061d942504295921e0a540b989bf0be125c6103820303dd25be09d890c92db244c369894a92d72d240d48b4a92d3124c18f847e92cf0e2c1b84945928a11f24b2c05503dd140643e8d0083af14040eb49638a7e14ea0ebc40d03de02040eb4961845e05820eac49503a92576484807d072602e21bbc37713020dd24acc3a106ed255e268875492a307b44408602929f0cb41b7429f94f2242c55082ff053d0a5e53c829709e125364488c429297244c40285550a1d25261c38374928f1c0c38381ec928b263c2414297852e086c17f8aa29287134445343ff8d7e0ffa2e7c6190b9d053e0a3814f066124fe1cd838106e524f648480d5126124e61438b8b173d24de0d384d1044124ce24d8cf08fff069c1dd8495111e13f43cd4229833608a2048c22f0212140c4228167111e024427e87ff03dd241e07f83ea80d30ccc034833a8233046407c4287920e0a1a29dc9070a750a6648382988ca7241c3294269920e09a2140c90705010a8648382a09157129408483e9131a0faa2ebc8ab0bad224e2c288928a231bec487831f07061442023c047004d24c648480310c5524be02587ca925b08bc36d492b921601343b54929821208bc0d28079039d249e2c186a70d411e965c784e10b3e1e92492c4a5039d1f5648a86df0faa12ea248c491043117ee3d485fa923f00140fd45f992261f542fc41f783ee07c4490491d802e0044198491b9222118402682ec92331184488435b88c20d6a48bc66b0cb5241e5d682411755095e12b8b23165524162c586e49207) (ReplayFast.packedGroup 6 0x146428645af877612542d7845c873b0e041ce83748823243c4028519082118d648786fb0a5d17162b585c48c23244461b830313d916be1fd83f28abf0ad43084537847a20321fac443021212941fa42658abe198210bc21704c914d61dd8495034e1f341f945078d4e1c42278c8ed0b321e8a272c51305911096102864081cf10940734491918e11562a987328327064c0ad84bc845309241144435912e310a16ecca705b90ec64d28660871f15442724347986e2444615854d187e307c18182d6836f243c15781b685ab18743a1864e853b0a7416a413d8f2a0a1a073c0e7068e1a5434f869b027a09cc4d58883122a178c0d3838f0df62444230890c871f254c1e983b1071e23dc486438f921615ac1c78911121a207c376888711aa125424043b19212204428683b111ee24321e5c90b0ad6207c092823881132424402851901110ec648582df12310e3e230890c868f069c26885e3027a0d1c1178883044225bc20e8875046e0f4c24a847e868f1bec4888461121903f6384899101f90cf64c8847e812b0d4404a83b085a31b0c1a042cf905a1d92164c235026a0e3a162cc4305273164218424b990e184a09ec1a7027908de194832b13e504f6486890f01ce04f447387fa83b70cc41a3413d826a194a07ec31f0869039e48a85e301ce04f416289110df624d407e890d0ace23dc48540fd962208dc12b800b027a178c07382c512221bec4378b23165624343d682cb16ce192c30d8935122a1d1c278895b08be115435d83bb0af230d413984d1059e345c5ac81db151a0a5c44a888905320b043388a8d052e22544b7890d0c361b442b480fd0d3a1a3c37688f716da242c29a881f0a6e1f543f4824a81fb15a46438cb11a86165c07e8c1f1122310c62c842b0cea30a461f82d70f3e325465488bf05460a4c24d8ca5192231ec638831f070e126404183750fea1f6c19e42c588c224320e1c037071602ca09ec5e3059e039c162896f0b5e21bc1e9882f05661bec4a389110402184415d40e7922a0b4407388b71056217a073c9150bc60b3c487803705a20b2448881c301d204f426886d10ad2243c073896f121a115422f895b01f9039e4878321047a0e2c01b85e310de27c44f382b307a602d405983730a0e021407386471216035c0d3889281fb0c8411e8201071600dc05a80b301fa0214323890b01ae00bc255848d06621afc0d5848485930b3c487838b006e113c16441d38932020c0e942d9921623fc3a1852309dd0b4616784d1034e18d209ec13d122a0b44230890c85a3244449485e30921070e42381c2827b0b3c2f184d1034e18ec0d3890f059e13441c588a705520b4409e813f05b20f2a31dc911114e25bc09e813f10de0cc42854635906224321e5c33106f50b3e48a84d112120b3c0ed85e3034e08bc1e581a70c6a25bc3294635834e178c2d7886f07a620bc1598611128e080415d86528797244437d886f12de0882167c98510560b3c48a88b710bd076e2f181db10222362167c9850bc624541678911105622dc46888a90c6a18e427f886f12de24da167c90f122a261445b882b0796069c154822f059d1246485881f0b06204431d86b70ad61f5427f84910c0b20bc31786050c16173a493c61d124d261648781a70ff5250e09a82269253243447bc135136923a660f854c91132d645b084db13190196370806490e7325c654454d8a820b5c4c28579186e1532389c3bb092a222235dc59b13f510de5ac83ad12c6263c21b41db910616bc43981db0e0e20444f441c390de279c389850c81fb24241c58201047a00dc0b180b310460214323890b01ae00bc35f80fd112620cc0f481c305121aea449c4ab091a1202423c619136e08ea408c58711ed18ee4ca86190c7608ec42388f68ff70eec40884950f9b0fec24042cf921e113c1678109092a223c4d047c991a21fea37ec32505d607a2339c3310add194e11784d10441184619487c8891726bc48540f781ee03a430843ff8372004c1ff43bf802a003449442df8dfa160424542c5834e250a0d1c3bf03460b7a160c65305890976329825c84d309a412e4217842e0b0214ec217053910ae21586728f3f10ac6404431885631fa12bc25708610a665d28298885b2d04216416182c22422282c50512111246248890a8a5f14bc487477d9366244a3bdc77b11251d963b989928deb163c3b2454b934e2422299c8e912150f7607983dc8987008400e853288a70ee409c84430fc10ef60cd87cc87131df42a542438986090a190c45307110c7637a8912852b0c84484415982b20a5206ac3bd063901963bf879e808300c406a8189008201924a4c31f129127ee3f8882693f308ec4a38872835b06b403a81ce8fb71f6c1d585c493ef0c7c1c3873490af15ac42b49f5892a11fa017c2b1005d275e35b87e88e5315a4394492d826a24b229dc137026607a221bc4370a7500be09b802e937f187435049ad990e3242137c31f04dd02260448908931717c44df85cc92ef12541e4847e845308bc1144227845e069c11347a39032275a284c90b01b225dc28445ff892a1e8a272c7d90bfd132626484da88db2394382881909c90b8629882e108d925d63f9858512e924d646c886e82cb059c49a8164930b315c4d648d99106186430d8947130922164848037046a02d2356c235027a262a142c8d9110a)) (q (ReplayFast.packedGroup 6 0x1c34167433d867a120a462c775105624ea45ac3bb07e707bc27e83f28caf047408d86568d0708bc34148b3906a094429280e891130c7c399486f809e1d2a434c44307651d8648483190ec207ba408c90f10de17ca01dc03b121d1ef611e87bc8fc300f40f447db82721f82281c495034e140a368c38b0da110e621c890e8f93222448443cb905a0f2a3dac77112e91e3e31988de834306843c744ff847613fa3d5c0110f55087610e89108f47048c3ed4237931208da3bbc7710f451d7e3c287c88eaf231c4e84377902a0dda074c0e910d11ca615b875683b307040ec45cb8ee2172a33dc7b512110986130890a828f0f440a341c38386242232fc7770e510e3e1c789128923124448944798d6e249a153c47908f909c6153827087630ec432f447b88f6242a2b3c2b90ebd033e33d80ce850b22d4142455f879e157a1ffc77710210e9e3bb8566801f003c1ff434987220e9a0c7c18f03d905861a4824102c1059e01c80b2812f0fc404b816691630ad415c81af056a06c415d8118902723a448747dd8b2e31cc30945d79162175a108c7dd1026084237bc64112050f0e1e186f68a7b1d6429e437d870a0df40c5437787560dda1f9c27d07e507ce0f9813090eb042425288fd124907d60fa887487eb0ee40f784fd04fa0fd204bc845012d1abe489827f0d5d1b9648882b70dc92266486824d02f50b6633382d8912b24c430b84fc8dcb116c47c44c592160e84026805e8873162c37285190871086626282189113244c1c38077111202e419b806d1071224e06986168c1b0ee426a82b70c19026e056809b08152226489838700ee0cca119c90f06aa1bec4ec823290eb02040e6486f9336171a434c707047624121f6c27907d913c63b884f090c70f6c423c95f02f120fe4418037121d20c62dd80db0ba109c6146827083bb07740f185e6901b0a2c1ad4807846212640d388ce811b069c24c808c8b5f16bc468847c881f103c0f7408f83de09ec0474801994e126a182c629100107de18281f68ff7243435981ef02221c02038c04f09bd019e03380708f8b24240c286b306321d8603e80b88bc301dc05c42678bc21d8413345b3848208d42d947ab908622ca3d0c91310d20cd2038c91300e221a43d047a596c22dec3d247a180e2019c19a476f85661c14250476d875620641ba438d900e0e323b1c45102cd13fe27f82388eaf0acc1548983121d1cfe484890f006e058c3734733870e1a02395c495077611fa38fc90b074224aa37ac6b70edd1b46403838703251b16303876c8b7301d42dc457f84fa1aca1cacc1f0afd0e461c883948d1b0f3443145c5922a20642e246598d4e12940408241118901fe374807f12c911b63fc878508d9189e15b86f4899f133c385460d888613e21eec94707ba07b2300c915037a1d5a003c6b1000d17863b4876304cd103e27e828b081d172e37c89fa8b730424306431386261f12178c6e1113d0bb63b8896a813b0bc404e82ec87b7094c1ed45af91aa24520b8c33102e10ed635b89be868f20641a342fb921208f40e142f985160bec17c43478fd20ed2185c40d061607da0c1c1390d66060a0ecc1d907621c7a184c2450e7d0b3602682cc843b0b5c1a38309043a268c4b1457b8d621572197c8bb065d14d64f189f489833294499841288f716e44d484ee8297052c23d4487851e23d223dc4d5087911c602282f088ab0eac1d08886882f166c2bd441399fa106c26044098dba180a1fdc3170c4d0f6e08e8176835706ac362439d8222060a1c0c6591362196a18ac8ed11961faa179c1c103b2196214cc04f009a16ea130c6b705e5039e26780e6828f051c0d581170bc106fe0888417081105c61d0836e81cf052c126885081c320ac42f40d797160a62067c677123e25c203dc4d1121a05c403d84611222113c395407b921a11842f186d1122a01ec3bb87330ee608ec3ba832d02e21144067890d089e1134073832d0eea178c4a983d308ba038424a847f0eee1dcc11d8771122208f42d78487107e0f2c2e580d7073a24840c5824704c206fc05d80b907222782073c9090b9616ba03dc5e30e6605c422886d112a60f4c48a890d01ce117c2278955121e1e8424a841307e60fec03d87330bc605c422886d101ce245422787a1062a14d203dc455082e105424a844d12aa08f403d8451083a11ec09d801b07b501ee24081ab066204dc01587ab0dd201ec3f383810315115648488110a6a239c41a883713f10e061c080bc858b224416243159222243c18f895307a62264238868d08aa0fcc295866708320c542ad812d0c011e862f186d10e6605c422880e712a60f4c24a83f307f6069c3d0468d8c3a254c47388d1083a20d441b89f90ad21ca4346865c8fb7044c30482d48c77220c37d895282e3243409a822f034e05c431d45b59212146c2ea85b4811324242c58088879708ec417850d031f242c35b83ca824f063c093850c8f9b08ec4f847b5806e0e2c05a47958ad619723b2c8e701991cce22c890c8e571bec48746d189a2243411781a70c1d006e00d86d08e2327144a546d1803200743d546bb98b210aa330ca8b1212242c55087b505fe10de4b1859f086d0b9e21b82e70cc11a3e2bc8c208cc3167c4b1463b845e18ea329c6d90e5515fe4888c350af215fa31dc10902cd172e48786d9100a243c44188750b96) (q (ReplayFast.packedGroup 6 0x126e449890885a7230c43642ab849a126a12fc2ab04bd06861dd81a0843b087416940f9826603e2217c2b3085d15264cf890a8867158c21944dd89ba243a251c78109450046008854881e71594318864681d303cc07446218c42197a3adc81911021faa37cc6f9104d119e43584d105921394194875a82f7239c233817a87df0f4c41583ee90d700b40a482b1008d086e10d864290c7210c36d4145828a1b6a42ecb6d0b3e1bca423c3730746245231cc913063e18e200ec0210046007442d840e8f831dd448a43d5845e0f5207cc11701f116ce40285190b6510de11a81c2875b0eb421b4395872a243a217c5e3085e10720dac1b50f811e264868253023a218a34bc4d113ed05964c5890e81ff03fc09989070afe059225ac0ff02c90a4625a829084d7242c47d89d684ab2434230811b04d6095402688468c23231c4e341b785061b640db45e18ad620642e14481834e12022c9c5e1121115f630e86a30d2d10ce2a986690fb215f216bc6110b260b5a214c85d10d60abc15e82bf087610a43c482bd057e239c26b84330a6a0cc40a3890c8f13243c0d288a7121202ac28e810912c11d3e486818b02721c02357c70f0f120c7c45287ea8b7b1a9c2aa85bc8913126426683cd091118e648983930d5d09ae486804d08c209aa2f8c4d104550bee484807505f5152600a82770e9d128e31c8548887b22e419e4335866e0cd41c882830be10e162718914847f0d1419f818a8433128c11f83850431107e15784cd087906be026841e823306bc08c81e8914f135445348d587420c7c1bd4177908e05da467cc371222198c33889d311210c1e18381f6919704d43e748c99192243a3cac8d10f290dae09a836a8fdf20ac290428d92220e8414644dd91061b3c26e45ab921e1fbc01385ab1211231611789f291430e4439a487b827221ea2bdc3b10d7215ea44dc019004223ca101c205128d06ae1e881aa830b061408182028cdf12541dd84848cc7198c3378979188522660d8888885b70a5c16d47a38ad6207c2e847538d4e155446387a28dab1d4c48746738daa243a285c02f0ce5137e0d8856713a9077648889150dbe077426f84bb065a142a44ac9110df617ba414c04d0742031a0f5c85b03d51b561aa89d90da909ae486811b04d51bfe3b886fe903b2cac165480f90660e2c1b847bd8042008c00e8493116902de4848831016d1eae1dd88ae80ff02d40b1807e8e47205437085c28d971b7436589508de72de45c746c7863e124c06a858a8d57244461a857913d91a6e44c87fa8d2f1ac4350429581b20a52324c85b0b850a563538294851b2444146891a83d704740f5885688e311c4486434792161adc2b5834681c3239c07046178d4e1e3a2c4c5470476141a2c3c6b70ad606f22b9c90d022e11c623081768687239c4c142f7993a0d0c64f42e592220b94230847105ed153e011801f02061acc2c44497928e1a6c34b88708157125c48740679226228c040806701550f1e22883c685370a6c485452b82122112234c10908d10d9e4028366852b153c14a44b38c360b7a24ec83704a20f7c3794425921e0e4c01b86aa87eb216c468848482d71dd43bc89f4806b00d40b543c592160eac44d853283cf137c0f385ea87670ecc04a82d980421d82153c90b103e098212fc02d0f5505fe486817f12820602127c90b0ad6206435b85990b81060e0d3864882f718cc45040d39212034c4ae40c3922a1b7c47a408d80262432045c3df10bd01be42d88d1054d01b6041808c80a31c942f740138282116426a84530f7a244c15e82bf00a2144c05880130116160c485824d02f501461dc87bd1226110c03684d508a60adc48882af121e0afc15e869f0f7a244c48a805109261d1c18f83610b16097c4158587093a0c140f683bf084901b6249809509aa114c15f82bd0f7a244c0a0831f0a2601b42c1890b00de02c2045c909046a0e1c01882e880e70e1c3b0406f80e6022c03740b1857e0af44078640812b0ecc1f94093911622343b4405181261ef448984d508a6050415e82bf064602c426a8453057e0af400f8019122a1ef44898141012a1a643498213049a014448585590b06124c08e87c9078901b64898909046a0e1c03e861700da20a2049c9150f7a244c26a84530566050404a86990d2612cc2cc85830ad6242415782b7057a0afc1918235070e1c8c487891107ea1b1c1bb86570186084c127824d078a024a061c9110ad606f4116865d0cae0ee422c81830a56013c06186df0ae60b6444a44b39216093426a845302820af415f80b087eb216c4e484b28307116432b8183003a008c1fa47bd922a1ef40a084d508a61a7c0d18683092a093448585950b22033415e82bf0662162a407c11707891ef626a8453028208bc0d181090d061254126890b0b0624240d686408f2f139415f881c82970abc0a5458b8a260cf2295c9110cd214ac2f5804f0a4612e40fd80050d65161e18f81fd0b2a162c485890912ae0af4272449d840216442c3890b12120b240dc86f684bf16642c7890b01ce2422058c22f0939025626a892c81270cac0dd8909070e097c03b8723101e02dc04980b101290f160f483c5132d1b1e48486c70f791d6648887590f2d0f9648a83e511a2221a17bc2f703dd16ee42183e28937242c129856b0b75092e24d824b194d120e46888c4859f) (ReplayFast.packedGroup 6 0x141c3da43478a4617543d1433b837203e206bcb6d0b3e035a094c90f1106163c3fc85c70f061e1c11d87cd0872103a074c6a701d221ec094432384aa242a180c0f101d607ba0a5c44102950b1660f890f122230d42bc82c485f31adc2c18753091614ba177cc290d550b963a9852e82af23740ab42958dae143a08fc85b1289028e4848583023e0a52039c82705de1e7a010c909121e00dc22782e505520e2c05140198042007c00c807312110106180804084ef0be43fd40d3855a09da04ac44f01a60252149cc35122210d41494277806e113c13b89ce818f134406342eb83621f8216bcc2b187e0b5a109c21302ed09d6484838b04ea0ba2172c909071600dc227807e85a71d0c29542d1970619dc5c0429385261a3c1c0427f8f822344300426f983e204c2a0879e800f069c00341578fee0b4a096c157025a1732133c6dd03f609960ec87568393236c471826682c7239c3f740518b0e01420afc66904c904be45f8d430ca903ee4858909083e1d82037c2130f8a12e2003c04f01f601bc003890f121206ac48882a905a101be4848007121e01bc07d812f006e0e2c02789150d86081416886c1106504be48482c9121503ee07d812f122a09bc12740fb921203ec164890a81f7245403783a71212001c487803711da03ec38785250d860704286886d046a11440af81c9086d03ee488806f000e243c13f8909046a04d44888909006e0e2c2b382a901f60bec35f40fb8b5e0cc41af80fb02c509fe2b586b70c3a20643b885e10c020a3c1dd835a84df0b24484416382c60b9204fc09f121501be484806f0592242a037c27f1226001c4878523122209bc13f85230a3e001c02789151212243c352891100de244a13fc90904fe0b24485427f800e24244898915121e09fc24983bb072600dc21280f912fa25ec488899d0992187435b856b07ea17642c381fb0dbe08342fe8323070a0cea0e0c459079a111a095c7390e8a21e2037c31f12120aa43998599064a0e4c30e82350ace00dc17582e900de08142c38881068d04a609581290d4102c60ab840a800f245448483bb01620c144b4842f000e20bc416842f122a02c448480f9066207f41fd82c91215001e19684910776013c07c83310ace0f44488863b000e178c3ab884f0aea0702217c91501621cac182c8e7105620ea058c3bb0c3a24544418909009e244c4b4806f11ce1d7c41583050f1a1e2c11d8901056610bc438843b1212244c480838709260c7c058874b00ee1f2411a87ae83830704426884b0cce1b64463861d03b21ac435c852d097a225c2bd41518b3a172a003c8830df60d544a9888b111a1cec3a084bb0fa61f5c193812f02a204b432988030a5a1da435180068d870b3c43b44478272111a1e8c2bf0d850bae484803707a204d411a82eb10fd107e11a893c829f0eec0a7841e90ff21fc35f4177809e178c0bb441f88b2110420f40c78776031a452c04f023a05f244dc7f91141225e46d82d2912706a43148968852b048414a4625823a05da0d9c1b304550f1e1e381ee84df0aa4268826e8457092411545078c4a186428343c3856e13341e1423f92260e0c11f4557856e155a02dc90b0742016c0d843438df60d0a063c31f092622ba02dc05b018d22462c78890865f244c3ba832e912323ac40b475b8ff21c143ad487b89a2094c09a8682881f220c286887080d301a404a41bf837e103a3afc8b90ebd0cce489839300ee0cca218c43508610e06614838090ef14941fd44c19922130211fc91304fe124c19d8069047d0e063d083808677244c13f849306750cce489827f09260cca3b5c3970ed5172635485c8902f1e142e343a5889e11441d2890e88630a4c40b84308e9b020c3a6432f865e244a436c61910e121ae42e8b590f4920e6254833c9053278c07e478989a2071a3bec64108a50a5614a89088b8f1fe437c440b825a171a10fc2530d6e087a203c4071322102a04fc6b7013d10de21b8908887b12a421e42f988c201341d082f8851307a418682888e6f20143be452b8cba1e2432d4447888e107a215c6bb05de10aa28ecb11052d0f6e13e88aa87030a4c21882ef92f230fa131c26312fe0bba146c22f0a550126024890a802f19741ed8380802b244400b801503620a32216c7370e6217ca01dc51d00750a5e14b842d16460b6a0e5c9150ad620a20e3c24d043d02ce0e381cb016513ae42182310db5023e275808e82ef05dc486423f847e1aca388c90b016602f42c185db0a91132626882b1066206820fcc4c912720a1c0fc8710881b0cdc3d78838861f242c55082ff095908a609a82288617178c22d8876859b0b3414c41e383be078c2e341f783ee0c3c20641f783ee0c2a414c915103e23d2388cb6d13b5035e5ba80d6863b0c7448945ab962212da18ec6d9118e1c4418e421b8f8e16aa0a1c21b028510c662d84308f3f316c3cf442b98b610aa413cc590f3d1e8644b8c448cc722443314287971a0a1a12bc25716c9136e12b8b668017095c00542c38586136a25bc2c316c50a5e14b84b68c870a5c32141b5930206d219ac7a106691b2e36581ec868f0d1c48a45898c3a1622058c1390161046615d81188fd7134446a46118c22244a2f0c5e1122917c60dd85f08e4721ec48641af835e243232fc7830e45191e414890a8acb007c44d436786ce243a1e2c3a10789))))) (q (q (q (ReplayFast.packedGroup 6 0x24d4438840f111a222c41785950a4a076427f857d10621aa401c80bb0c56157405a80850722143a04dc6b7046a19ec48a881f0ad6036c06084d1000e17442cc88fb040a142a037c8f71215014e1678151082e20bc1574041922a2444020881f0ad61adc00083a70c3a136400389ab059e231c03789151222010440f84d90c3a001c46d8001059e231c1c5803700a623b4233405384c20a5434388fb0c0e181411e8823010e23fc2f480530c9d01be48788830df601bc26c802a80df098414a818f0d0e05cc303814f01cd014e04981dc80831364485802b834e0b22000c91301c20004015802f8b1e00fc4768387122a18743af802f0d6e11e41c285070c361d6c487402f922a151c30e846111da242c1d0804d04aa1dac017890b05521faa017c90f01d2143448787f90e0a220c2a3861d0b1e23b4436888103da1b2c18a84dd00a6146c3e182d28057010435b80e10002166448a856b059a04d411a802b1032118448983870e9601bc02086b701c200042cc89150ad60b3409a8235122600ba037c3d1049e001c1b68365013a0c02015c02b07a603840208599000211844898387122a1adc2b58235026a0b343a5806f0b3204d435b89150ad60b3411a802e80df093c07880eb011a20340f7402f849a13442f88573113100ae30e80e1008200044898387005600fc4768599122a0a9c11a81350256001c228888306da1cfa015c0e1007e23b40208915103200044898387005e08d44878883055e04ac23b80850055010600085671216010400a84d109c901060708041105e20b42ce8001121624541e9832313961874026846111da244c18f8387005e243c09a874b01f60a2c037861b0476220410085690a861be4042809b015a17dc08b84e908d62262037c90b026a00fc48a88ed0c3a00bc48781570e1e01342b383870afa27c411a824d11161cc444686470ae611c41cb811d0302248c3f6842d0b520a0c01c855f05d100be00c8567006e00bc09982350df901064858041002a038401f80010ace244c02683a108c223b4037890f11061c14438813b0e9602dc00c83870d660c640f3859303d102de00a809d06da1392037c0011216244c1c382a90fd5010648a803f0002159c485861d12260064026846101c20c7c1c38815026a1d2c017890f0c760abc39e82010b361e1c2b485430d7e03ec042828b015a1924274402f88c20aa40208276805715ac35b8599016d0006070803f12221c3c48a881511da244c30e875f00de166435b800102520d7c1c9400180de00fc0708599046a24542b586b70c3a244440a8913070e134400382a7106202dc164802f0c56021403b81b9121e00e4015847703d20abc000882f09fd01be47b890a805f134416481b9037608d409a831f070e00dc017867b04ea20cc35f87fd051202fc03742af8e1e23b4441886d08161482046c56b0d6e187440f82a7139a1fa443780f101d607bc002874301190386070891309a227da070c4d101c108fe4878913063e10942278333047e0ab4419853b0969038637682af121e244448a803f12260c7c1c3861d06ea1d541d582ad05620bbc07082af08ce243a070c90b0d6e15ac1a180e111a200240ef878d0f161974003823b0cd6199414a8163110a17a44204343921e244c18f875505620ab441442ef92260c7c25488b90b150abe157803f1222245448982ef05f3069c07e42ef8686038430c861b07bd0abe489831f087a069a14ac90b0ad611ea0f3c133022e1c020ecc8fb0769039e488881f105e18140fd86d70dbe21240f280e71382179a0dbc90f183e0bba0cac913063e0ccc407415f8eb217ba0a7c90b0aa61584327819508f5039e488881f0bd500fe1de84cd078600fa050c7d90aa612443088779114100fe48a8911029e00fc47b890b103e0e9c35b856b118e18740db81c1121e220c37d82f9000e13bc0b980a112161adc30e89150c1207641e5884881430d8c11685dd02be216c46988cd023a1a3414785eb03ce0f0429685c8811b0ec418d811d014100fe48a8913011a039c48586b70ad60adc30e89f7103216641e88299000e1d7c01f839281cf0adc444408d81ce244448983cd0382243c37d8883011a0c7c48a890b103e1adc30e82a7013e273400385d30b4e1d4437a84ce829f0f0c47684d7122a2444214890b029e239c26b88ed12060afc15e8828829f244c11c8583000e0a541c582af09ae0dc40a74295860a243c48886fb079a244c487890b0d6e135c30e891511060a540ec88670ead0a56488890b103e15ac35b891308f605cc487861d045a216c1b184910ef211720b9c173052908b6487890b0ad6244440f85d9045a0d8c14ac75d0ab508e648988c712161adc48a856b103e0a9c04f8549000e16842d385ad0ea616f419382948173242c48882a70b22207c2b5847b0d6e18742ec822d06c617ac3ae85e50dc208e405c820500ee1bda214c4d7085e10a4229442f89ae23b44898903057a1e5a172c2e50156169c219440b8c36102a20fc1a70591102e440874703d90606466891680e31c040c085e300e10f46485859904c1077e40f858304b618a435386f511a215ac35b878f0e4a0d1c3c588350dc21c340fd87d103be180a004c6b900110e4e2688589000220a21c2c32509a20c7c48a83830eda160c414835f826a00bc15887c7009e09821adc3a711da) (ReplayFast.packedGroup 6 0x39c1c38599122a04d406382350119007e48880011226124c00f895b0bc6003c38780e7070e23b43de891510321d8404a83b300ee1f14107890f08a202843ac86190c3617bc440854513f21b841268062803f244c1c3800100ee008c00f82d880ef0ecc4aa815302aa126c2bb84fd00ee0fb429d402387e6008c3fd40e98d660e740f740e79216093411a8135034e15c2070c7ad1039001e3d6800680fb244c03e834d0841036e33a8767073204ba033c0711a1e019c14e40c59a1e085c033c53100cd030e61a89110ce21a3c33140c1841a07ea05fc6e10f7d02ee163868a81730b1c68140b790fa1a2a05acc97195502ce64a867c8017002c32640ad8016192a038cd430a71019e6a1863c80c705fc038405d80ba018c03340a188860e9204dc74d1225021e39b891280df0c1c0fb404180820b0a034c4450431014e32f8914801b003412f405188620a4a020c297096d00e61dc84590295003e268803906520cac275800e80730684007c4d10082159c03480410ace003c23a80f90661003e01c89150c3a216c2c3804113ee1af4487800f1142014c028406980d20cec198406993ee1af44878039001e2454450806907761172034c61d0dea014e1d388e70eca20ec19785950a3e145c38386ee80a3069c39540418d7a243c48a8039001e244402086bd121e244437d89150072207c2b586b70c3a003c42d831b0b0e23d406180190cd61d0c446888b0e76107c028404180821bec40f856b0d6e18741d3876504fe186c2ca85250e41014648789110df6207c2b5822d04da13ba020c1a70cdd00fe35b8583068d00e6268841f121500be23081be8057110c32087da802b069c395400f802a243c26881950202003a00ac0150d2e244a00ac4d1002900663ac8050802b1bb44898387063e00541ba83ab0776124c48a87f51126244437d80190b061adc2b581df0b0e0d1c3928657067a01441098362803300ac485401580020eec48988930f7a244437d8493063e0e1c48a87f5002a114c0da8377038210ec434801912161adc2c3872500722194017403992161adc39285870ad60e1c488831f06ee110c37d80b9046a148c4cc807f03f6215439d803903c617f200ac6ed002900be3ac88948033110c1c38019063203fc2c98640802b00041dd89130926245418f87f511261ef448886fb002a186430d805307be010435b881f0ad6195c32e866d026200bc03786e10b85005600083bb1226124c48a831f0fea224c3de89110df600541c3803f00821adc11a856b0cae1974336813100d200bc34487b101d62732034c23512261ef41dd8493063e0e1c0bd81350676148400d845100d201fc13c87c913d501be48a856b0d6e186c30c83df11f60f92029c2f912250106015890a807f244c249831f034e0cf2017c9151222207c35b87250b0e0e1c4a480c50ec2000c028817706c5005647384d912260eec18f870a800f050c165400189a2001c0008753122a0c14463801505660104487838b007e245400380150082243c0008911005e1f94288858308ce08e2020c2b3063a1c144804015800e00043a98915060a231c00a890f07160104154803e8083005448780370716001c000891512221f9401786b70ad6160c23382350472020c388403f80de242c35b838506b61cd41b98779078a17e406c402f8002245400389110fca243c233890a802b001c0008915063a005418e831f11060c143f282e50eaa0ac41568828802b244401789f6800f1bb4268803f122a014c2b5809b121e000427883a7015a187436c8883008211842b388c7000e00540438707128e143410286070b9e0cc4424811d01660dbc20c83ab090e101a043c90f09e20e1c05083910ad61adc1d3861d0db2220c46388c9094e17cc04389c50ee6253c28783ab074604940ba81270d8a18142948848810f15ac35b86d911061b442c386d9110613ec36887b70f72181409283dc807f134401f80530136243c48a800109e20e9c05680410ace001c4808371010e15ac35b890f09e20e9c30e888306e60dc4050884707561de41988595052a08141fd850d02e6099c1ee408784060cc2029c90b09a2005201fc915002a262402080ad0002026c48786d9110625643b887f10e0a27840434015808202b405a80410002026c4878915007e159c4768053002a139205ac3a10ace0dbc0d58330815b000448a861d0136243c36c88830082231c15980ad0c32186c18b80b5074e13c435b850d04ca1b4426885670e6a06ac19840b589a2242c02082b50ace1392043c90f0db2231c27684f3047a021a056c915013602b40008041016a243c15986d91106231c1c8838706ae0d4c25385f3016e199c3a186d1064e07943b9850f0c7e1914424882f0392076205bc56b0d6e18741d880b30cb902d6056809b121e245400084f10082159c268873503560cc2059c3bb12e60f843fa40ad89a2242c02082b50ace139204dc09b015a166411a86b7122a15ac40c867b1062134400340ad89a20104154856703560d0204dc04112161344037c2a90716159c340832909c901060208001122a00fc48882cf118e01bc1d386b70ad6207c11d8235015a01bc000891512220b3c11a838b006e070c33d809b104202cc0e284d1122a207c0008305059e001c11c833d052a23ec3bc85df0bca18143ea81fa815b243c44186d90df6)) (q (ReplayFast.packedGroup 6 0x10468b877b19622db409a822f0212106c6778b110cc2153413786790732321c3d48cfd00861a14168807b016d016608482d10f3a010a020c13500b20af4020406198e62a2c3218b5900de307c5cb826904ae2434484805b05fe018455080070f4a12fc331849f16c2244c25284d90346243c67787ad04520efc5b688e519622c8c04781f918520e043be8d1716220b9c2a68c7b00ce19e44398399117e0082033c135193a327c44e82f70696015c22684490612088a030c4d91196243202dc90d121623da02ac90f100a239c3c0877f0476148402a825080af04d41178105051a21644554055921e1bec21c841c8057051c1dc84cd08a600ac15e82bf065614d2029c13507a9010e48788050df618d41aa87630fbe0634369871b008607ea01ac5830069010e2ea802e80830afc477403d89aa24b201ac6b7091500be291853c8037161c029401988920fac1f880a7084607ba00bc90d002e0424227822f026a00d400c4017922224340d180170036005419583310362052401e401b922a2434488801703121184022801b09a204d443088d10ad626f432b817c80372434488801712160e840648055008604240284017922a00bc1dd8495121a068c484801b121e201448884610e26120400a84d110b60cac19881b103fa012c0a4892f021208bc47b83d50ffe242c2c180fb0ad6016c44f8016805f243409a8915121a010448780571212160c00d890d1222201431983bb11a215ac35b849500c208bc084819b13ba223c0f0802e80c3197402dc1a70a0604040674057845e042448881a308c2242c38f8063009a0e8412680e9013a06c402d8057092a073a020c9150036019c4848061121e03fc58884d11222183468b890d0f9e0102033c90d0346242c126891112160e84026805f08c203ac074805b0139018648684d911ca039c0308d1716222454020c90d04521eb46588b971222010463884a501aa019c0d3404199de2444545864316b201bc60f826904ae2434550890912160bfc00387a5097e233c61b894d16c20a7c0fc807f185201045b689db01e201cc00d85970cf20e6463d8873117e0082030c60d1221006e48689110036244c06a84a5034603141df82ea80a308bc09a81688037244c046891300360eec0d384d112d1006e08e8913094a243448884610346035400d8081021208bc1df892503ea07340f481a9040e012c48a856b11a214aa00dc91312220354030890d0346243c08e84a508c2242427e80c5077e06c40f4892f009624540488249125a0144263801a8123244423086330ad6234435b86f5002e195c0c281ef0152001406c83c480c3244c048891512260184040891101aa24340d1811d094a11840848229045e0efc49281cd03d206a42b588d1040e012c2954091834e134407e4061921a068c489891101aa242408e8061121e129411480c5077e06c40f4804b117a245423684d111a215ac27e8461012226f443083ab0a56195c1ae83fd030a22940f7815d07b50186486824d1222013448984a5074204640408109045e1f9c0e6806101a104664868911122601341d0824d023102a6489891103de0a2c04e826305660ae40d8831301520c3403c8334823b2434485824d12262434488890b074201340318119834612944888461018a0efc07481b1013904461f986b3022209340bc4117826a0aa402587c6820316d438e8241020103de3c680f6821f247419585ba820302142ff40ff8b0a1dda07dc90f0e060d9a078cc37050e1ecc10e40eb845e0daa073c4d90f9d01be12b80ac8053242440285510ba6058200dc22f0212066c25280d5018a0efc2b28651116204640f8806f0052075c27e828b04fa0fa415284490035031625280d5077e0aea05cc1a701f902de67e8cef18fa324405a88bf0a02343c170841319e2214c3ee880081430e6c1b940958b0618cc22a836e80330eec0d38495021208bc00c4091894a12841df80d505720694462407b951624244858aa100f5023e545830f12110236252856c80ff1aec21583030f750066447801880fb1b8c0d28090804333bc20d80b719fa14046878c87004101ee17f828080ef0484087891511a20f7c2b1819913760fda038c31f0341019e1df88c4802b134400a406392160934262405989aa114a029c911103e057a028c39f09960a4200fc435003d008e05b8cf100e202e4062400f99fa321c0288767117e0a8c63d8c91001d008626082e0803f1aec21585791159003e42989ef0836003a00dc33f068a2482007c68500cd00060c186ed0002003c48a801b09e2243c1c588190b32187435b856b026a0d6c11a844f006e261c010867b0e7e01fc488883106da0da4419800504f6013c291805900f60eec3a185af0a55006e485824d026a08d40d385708033113c04740018776003c48980e70002245400d8785070e18a423088d10d6e15ac00c831f0cae17842e2828f00fa1e4200dc9130002159c26886c6803308d409a801a800324440008913001e245407388190b3223b435784930d6e15ac00f85888003000400c8913046a24f200cc915001e244c1c38018803f0d840294019849e08d4078400192220064489800110d21164489838700021ef43b080228033244400f802308be178c489849304860c7c11f80c71222003c38780e7122a206430e86b706c20062011c913001e) (ReplayFast.packedGroup 6 0x13443e08837106a155409a8789121614543f185b30441002e0058909121e00cc486891501fe23dc485400b8c1a134448780330022007448a86211212345c02b88050aaa243400586a71386008c47b890a8047187440285550d6e15ac02a86cd0ee60eec2478969090a1e9c18d400b983e2db454586430022167c0058b11052e136c435825d121a1eb459182db13be035c331859719de2e5c09a813d038e30a433087a10856204c1378cb10776106c4b48c8718e21d9c63d88bf0045005600a822f046d007648480590b060044485861d121a1a4c38f8063072e243409a824d009a11841dd869b08e2007432b4059921a08bc30740579212243c0088915063a0c7c24984d1067900ce306803280ab08ec23c4033921a00cc09a84d107a90116268824d044900ce48a890d00220154484890f008a244c063890f0022015402b896f12260c7c02c890b0742018c12680330191011602d88831056011418588b908f2022c48585a3009a0934312405b922604d402d890b07420134126805f0066032202dc479121100ce026849308c21ef41dd80330221016630d861907be18a448486a70b061bd412d80a30f1e251c12884d111361c9c0fd86c90811015e30d861907be20ac45c885e80ab244c26880fc80473244011401189a20042022c61b0e0e21c201ec615049500d64d680b48053321c05940238cf2214c1cc8022802300442588909000e00a4337890f00ae021411785fe805301c4008c007008a24240148011122a00a4484890f1226001c022803500aa1cac19683290656220c48681ab066214ec0d8804b007a086a008c911122a244c48788830db2104437d880507fe0b3c0f686050ce60e3c008832d0eea20e201ec90f1226201436c838f12161adc2c183ff1106251c302822f007a1c5404285fe80ab24240038045005200d448a890d0e560ca40d58913121e220c02a80ab0e5600ec1958331036214ec023405592260ffc02683a1121e201436c82b30e0a251c0b8894f0c0a04dc023838f00760bd40b240359226239c3198483122900a648780071106011448480fd1056239c014803512221bec0b1863b0dd621b430d888d00aa23dc4864055922a010e48586b70b06022c2eb89cc806b245407e8909000e0114014890d0c6600d448586b7026a160c0d5890f04e6239c24c888311a215ac3ca86570086015415981b10e52080403c823b03a21b3c02c80ce80ab2424003804501fa00a401a890b0d6e243c468856b08da239c415831f1106016c003804501fa00a44868035121e09cc0308633121e242c484846d0d6e156409a8583063e12bc255805480c30eec202405b930621b430d83df0129016605885d50b7d01563b7873507460df4452403591ee2432014c04501fa18cc18f890f000e220c484848910b6245401489110df600d447b890c806b242c01a85830ad6207c01f86b70b0e1d442e085a5046500a61e68915063e122425584af00d203f424c8457056e243409c805b00aa22441b8802906fa016202ac90d056e0e84372846f08061a04065805480b7243409c862710b618cc485885708da07ac35b85870f2a08bc0148043030e07fc452865103a2142408180810b19004648987d90021016612381ae80ab015448640438086243202bc9130f82021a02ac45b009a1c8c12c874e808b0f5409a890c80870624022817c807b0454096850880530adc1bc843f0aad00462a8850e800f24340038011089e042424a822f026a01f2012c49509a2043c3d54017922a207c3c580be800f005c486890900b6001c012803d122a243c25987130776069c014403d800e244c18f8014805315ac01f881f0d6e1254268816b07ea170c1788600804b069c268822f0c1d0086268892c800f2434003822f026a13440d94007921e005c003805b004224242c1890d0c66128c0848135096622cc117803d004a114401480430dea245201ec9090b06243c1178633026a0424221802900861bd448a402591ce243c37d886d0a4221e402a81ed0f321b34396881080432454484890d002e243c02d8007122600840f9811b11ce12cc37d8109094a160c319822f026a07d443a8085093a0094228803d0ec5009623187bd116a1acc01286e8807b15fc4554021922a0eec02d80070d6e18cc3ca856b1212005c01f86f5103e2434487813511ce08bc489802109661bec08484a5007a03d4083883710da1e3c228879b108a10544b8865900ad00f646883df00ee0302010c007121a016c48983b90272110c261803d0212244c25286b70c6608bc04b8081039a081c3ca8914800f134448a8a8b0c862d640378c1f172e09a4486890f002e016c484822916da095c030822f026a016437984bf0cc60bfc4658aa1000e2d845ba893918521e8421580411a2e1dec65887ad19de165c591808f13b6258c2a6826f0cf20e64588807b18fa21cc45f802080c3134448a8c731516190c5ac806f183e2e5c1348257121a242402d82ff121e005c4658aa1000e1e9425f8663093e2d840208d1712261eb40308cef00e632c4591808f03f230a41c08b1100ce0eb433c854d073231ec43988bf004101ce2c2881680c32454545864316b201bc60f8b9704d2095c486890900b60bfc487801709b2232c55080070f4a12fc33187ad16c208a459184ad03f230a43d0842b11a201842cb8775103e))) (q (q (ReplayFast.packedGroup 6 0x26487800104621ab423485b9027e00240f4401f90b62344337401d8132037407289208037069440581e8802f00c40c48050802b110c29b400b92260e1c04d400180022432003c3d907ce11fa002c90d002a0eec0058005121a1344003831f07061cd4003831f09a2126445780170016001448a88d1004a242c2b58325070624242c287850552134408b822f026a06ac0f485f104a60dec4de8454800f001c48680158072002a003c90d000a005c00d8915000e13444898015026a0f5200dc913002e243448a802309a204d41ea4017802e134405c4017921a1344014800b004a242c4848915121a006c00f856b09a2005c2c1801c805304d41ea401f91da04d426883d48037006c48a890d026a0094485856b09a20f542688017004a242c00589090b060076486811703560cc40d3833d091a0c8409a84610d6e15bc00f868307560e7c12283090532062c17e844b042a05f41fc840108f9006e48489130fe600944858585121a134400b800b122a15ac40c877105da04d408b87190e2e007400580171212009408b84d1122604d43b881ab034e0cc419e84a90bf2006c1ea401d800e0eec19d83890c3e015419883e304e226e4289885b0039006e3b8890b10321fcc2c2824f07fe0c5430280d8802f001448680390015003e0b389088013034c4874005921224440078915004a0014486890b04b6005c30b801a800b003c4868911122a006c484800710560094485800b0c66239c2c186b7054e002401181350a4a244c117831f093213440d3822b0a9e017428886f50de20a840218005078e013200ec21f110d006e2688052801f003c48a8909004a242c01984d115162a8417f851d0b5600d45cb84650279003e0148033121200944858915006a2a2c3218aa105fe147426d85ab09c22e5c25f80ad0056007426881a701fa244c2cb8c71052619e46588d17186a002c007801b05ad00d648584d1034e03f4489856b1222207c2c186b70c3a0eec24a842707ea05ac4434033806613440d380fc8067069c484802512222454489800709a200cc395822f046d00ce167890b103e160c35b82a707fe14940f6860505420eec0b587d480570b040614029834e134407e890d005223b4268813507a900a6012890b12121614488881b0e1e244c37f8914802b242445d87c10016239c1ff86a710be20d422781090f1e0fbc00a402591ee2432011c7c1105622dc473885e803f0aa41bf80a0803b244461a801e8017069c005401b921a1eb45918b11172e08a429f4015921a118409a890b00c61a6a008c443077213e2005c0150016004447380328023005448689150016134c1dd88e7190e345c0118011002a245400d812302262424353800b09a6243c47388db11c603e44b489130aaa201404487130c3a199c1ff89f506560ca4198853b0362012c00e89090d4e1f2c1db401d92160e84023803b0a9616c43488495076212140cf860b06360b540f68397118203ec27380488037005400588e7121a00ac00d80150016239c389401b802a002c47384d300360eec4b4401b801600544738d1709a6009400580150d2a1a7c484890f0022134c4738913100a16dc35385551386006c254801d12160e84014832d122a1c542f680c9121900a600580150d2a1a7c484890f0022134c4738913100a16dc35385551386006c254833c804b24546438022803b24244878913100a004400a86a70aaa270c00588e709a6028c48a87150ef20cf200dc913100a155430e801b0e8607ec0cb81910bea1974196811e8037244c4028555062225b44e28914802b005409a890c802b002c26983d4801724340108011002a0074005890d122a18a437a88f71215002e4878011002a007448689150016006c47b890a8037234448886fb12120a1431480a30d6e00fc00d81fb0f2a0844049401d803a0094486401d803a24342688040803b002c487890d09a200540088909003a245402f890b026a071a00ec90d09a2245400e805b121604d40e3401d921a011402c890f001624442bc8c35172e307c5458643121a2c8c07084db015a09a4338801110ba12fc4a686bb18e60b140148909002a245402b8cef08da32c41cc8d1716da134420d8c87026a2c443c4801d0f5a198409e8395036e31f430a8613007a00d416e80bb016d0116022890a80bf2344333862309a2244412d856b0cb62384305805f05be0534113405f802e07b202dc00b122224342688909103e160429282ab1285015e468890f0df6188c45c88831056260c08688a90dd6202444683df0f12067448585590f2615ac02b40598016244448786fb002a004448684d11212155440289151076019441b80590a321b54282890b026a071a02cc011002a20ec3e0890909a21f8c4858135038d015e0c086b50cfe19ca00ac4d100290136417886c802b0054019c02b121900560058d17190e245400a8023802224241dd89691226243c4868a8b0c862c8c07084db015a33f46388597063a33bc48887e51962106c2bc8c35183e0074270825d0ce2127c06d82c501ae12c41d4401d921a1eb45458643164603844ef88f7011d002e00e8011004600cc005890f12122454044855504aa242c07b80cc80471c4c005401d80161344486813507c5002e484890f00660044005801d011224541ff8764803b00440058909121e00cc48a890d1076) (ReplayFast.packedGroup 5 0xc004800d121e1b6444181a7092a007c00d81cf05e606f40fe810b0c621434424402780060024006890f0db20074010831f097a0cac005802512161adc441891509e2243400284d103260c9c37d870302b204b400c891105360eac47d820509bd00860058003122a002401181a709a2125419e401d80061f0419681a709a2125419e401982b204b414a401392161adc48788831192156c0148749122213fc1e58605009a18ec3a8869f0e5e13d2006c91500160014012890b09a2004c2b5802b001a007400c400d80560084012890b122a15ac268800500260e2c486800900160044118800d1222009c2c1869f0d3a1644286852108a2220c41f801d026a18b401640278056002c48a80090006003448882cf113e00840118025121615ac35b84d1000a004c48681a7013e09840278027066200bc48a8025121615ac26880050026002c00e86be805f076c2d78600805b20cc3734027856200b40a48026801b00840058003122a002401184d1000a243400081a7046200341988006805700840058003122a002401184d1000a00040d3823103fa0cc4003402183462432003c49512ee001c0d6401d80ea0e2c118890b006e0bec05e85db0a65006648a8003000a13441968771062e259c1028832802f242c48a856b04d6227c30040138716004a004c0050002125448a800b0006069c11880251216134400485b90212090c0ea84f1111e0084488890d026a005c2b38851079200640d181b10a4e24fc00e4021921a00944858915103e001400081a7092a002437d82310bfe0214084800b0006134401086bd026a005c430856b07761ffc0b583f50b8603cc370823b031e18dc300801582e605b43ae802e8027207c4f288d6801700140c1890c8007001400081a70462244c18f8499070e020c036800b066e228c05281ef0026000c48a4013806202f2001c0050002244c18f800b100e0f5c00280010462244c03681a709320c7c1c38083066e228c00580a503de03b4077800303a6037c01284d1080a004c48980050002069c2688709063e00944858387046201b424c8083066e228c00580a503de1ebc2368639121d004e4fb837501c60d441d7820b05c60d3c271867709620822008c0050002069c11880150022244c18f8499070e074c041806d06b2002c035840c802313440098911056e0042009c90d000a0ef4012890b079a245440f856b0306004c01581a709a212540b583f50c02072c34c86310c5e0ce41534013922a0094002890d0306242c009809f103e0f0c488402b800a069c118825311e2243200ac005000208c40d38141002a02bc2ff40298fe22282012c8f71219)) (q (ReplayFast.packedGroup 3 0xc006890f0016242c48a84d1000a00641c684f1121a08c439a8329108621440d18331036205ba00dc90d000a069c11884d10db605144318149079e076a00ac90f122a242c40f86fb002a17ea00cc00b000624540048023034e1344010801908e619ba00cc01b001220f40028001034e134448a84a907ea08c4486802106560ca4431831f004a242c2b5800b0d6e0074001800d121e1b64008888309e217fc04280f309ee1f64013832702b6006437d81a30756137c48840279106181424b81bc80370014010800300120074006890f0db2209401384d1000a0004118890d06560ca44318025121624542b5800b0d6e) (q (ReplayFast.packedGroup 2 0xcac007802906920dc448882b3059e004a000c0150006002c48a8009004600740128005000224340d3823109a2006c00381a31219001e00386051216245435b81fd0ace244440f82cf003e005a003c331000d005648a81a709a2007c012890b122a15ac00586b7003a0024006890f1106000c00a8911004a) (ReplayFast.packedGroup 1 0xc48a800b00220094485800d121e13c40048005046213442b58019071a2014000820100ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840000000000080500000000000000800a0084000000820200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840000000000080500000000000000800a0084000000820200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000000000080500000000000000800a0084000000820200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 59, 86, 91, 101, 103, 115, 172, 174, 183, 230, 235] 0x840000000000080500000000000000800a0084000000820200004000000 hsat ?_ (by rfl)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
