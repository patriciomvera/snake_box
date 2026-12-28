import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc54839)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239471865)) (.fork (leaf 0x15623445883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c234467891)) (.fork (leaf 0x1d21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x15222414809)) (.fork (leaf 0x1ca29451825) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1aa334648c5)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16e27c4c897) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61cc31833) (leaf 0x13583a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1be33c4f88f)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b61742d853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1da3345686d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3544a855)) (.fork (leaf 0xfa1b43584d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1622b41882d)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ca1d434865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f478881)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e434839) (leaf 0x139842))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb5563234)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21642b849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2b44680d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x4207c0e81b)) (.fork (leaf 0x15229c52889) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1131c7)) (.fork (leaf 0xe619c32863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1161f7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21dc2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1da394668c5)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ba1742d84d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2644a893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee35c63897)) (.fork (leaf 0xde1ac2782f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de33c6584f)) (.fork (leaf 0xee1bc34867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x20220438841) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11d80a)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5989b)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x120890))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19a2744688b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21a433829) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7a0d40e815)) (.fork (leaf 0x1131a5) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x10f1c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13225c4a889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3746d89b)) (.fork (leaf 0xf21d42a835) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1622bc568ab)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x114a27)) (.fork (leaf 0x12e25449883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3582f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2b45288d) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ca19422825) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x85)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021f43d86d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xea15429815) (leaf 0xb956b236)) (leaf 0x17e2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21642a849) (leaf 0xd159b244))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19e2444788b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e636c69893)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x131832))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1941a825)) (.fork (leaf 0x15e2b45588b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e334658c3)) (.fork (leaf 0xd619c31823) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb155b2b4)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a632c61883)) (.fork (leaf 0x1ba1742a81d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x110619268))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xde1ac33863)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c629c51883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e6394718c3)) (.fork (leaf 0x13224444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722d44c839)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc758730c))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233464851)) (.fork (leaf 0xf21a433849) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x10c145) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa33462845)) (.fork (leaf 0xbe16c2781f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1101d9)) (.fork (leaf 0x1ea1d439865) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17a2ec4e89b)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x10e1bd)) (.fork (leaf 0xf617c2d81b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1a224446889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b43282d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x20230440841)) (.fork (leaf 0x17a2c45688d) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1da3346284d)) (.fork (leaf 0x1ca1d436865) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c470881)) (.fork (leaf 0x13a26c4681d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11b806)) (leaf 0x17a2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b21642b849) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239464869)) (.fork (leaf 0x11218d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b635c69893)) (.fork (leaf 0xf61bc3584b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14227c1081f)) (.fork (leaf 0x1722c454889) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a232462889)) (.fork (leaf 0xd619431843) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc33857) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc21742681d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa25449815) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1b23542c855)) (.fork (leaf 0x1de2fc588af) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c23827) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844f899) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x2023846f8d9)) (.fork (leaf 0x18622c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc05792f0)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xb215c2a849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2744888d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21a432849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021842c821) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722644a889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ea1d432855) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc21742d81d) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1a626c49883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee3646b897)) (.fork (leaf 0xde1ac3384f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x5702e)) (.fork (leaf 0x14227c4d81f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021fc3783f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xf21642a819) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1da394668ad)) (.fork (leaf 0x15e27c4788b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1b435865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x620bc1682b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1a432845) (leaf 0x12a824))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021e43b859) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb355f2bc)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca324628c3)) (.fork (leaf 0xc217c2d81f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x115195) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61dc39863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023f44087d)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a233c66891)) (.fork (leaf 0xe21a433865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1111e3)) (.fork (leaf 0x19226444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xc3d802fe)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ae15c23817) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da394718a5)) (.fork (leaf 0x19626c45883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e234467851)) (.fork (leaf 0xe21a433829) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca354648c5)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b23544c859)) (.fork (leaf 0xea1cc32855) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ba3544e895)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1b61742d81b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1131ed)) (.fork (leaf 0x1a224447889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1ac2682d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2c4568a5) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a23346284d)) (.fork (leaf 0x1ca1a432845) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023e478881)) (.fork (leaf 0x10f19b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb6565234)) (leaf 0x1ea2f45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b21842c857) (leaf 0xce595242))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a472869)) (.fork (leaf 0x10e18d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61b43582b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722a453889) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19231c62889)) (.fork (leaf 0xce19431823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13e2744d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xee1cc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1be35c678c7)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ba1742d81d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2744a893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee35c4b857)) (.fork (leaf 0xde19c2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1be33c4784f)) (.fork (leaf 0xee1bc33863) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7506a)) (.fork (leaf 0x14227c4e891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1151df)) (.fork (leaf 0x12622c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbf57723a)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea39452865)) (.fork (leaf 0x19a2344580d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a432829) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ae324638c3)) (.fork (leaf 0x10aa13) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b22644b889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfa1d42a835) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17e2ec578ab)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a625c49883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe21bc3382f) (leaf 0x133836))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2b44682d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x87)) (.fork (leaf 0x1ba2744681d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125643274))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xba56d236)) (leaf 0x1ee2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xf21642a849) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba35469855)) (.fork (leaf 0xe21b43584d) (leaf 0x105603262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde19c17827)) (.fork (leaf 0x1762b45588b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca19431825) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b627c4d893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e43b875) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb255d2b8)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc217c2d857) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d4798b5)) (.fork (leaf 0x10f195) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61d439863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023c440871)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c2344678cd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11620c05803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x19224444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc357f23c)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1171b9)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2444688b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1e234466851)) (.fork (leaf 0x1d21e434867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca35462845)) (.fork (leaf 0xbe15c2781f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1141d9)) (.fork (leaf 0x1ea1d439835) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1da394568a5)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1171bd)) (.fork (leaf 0x1b617c2d81b) (leaf 0x124898))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x1a22c448889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1da1b42682d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda19426845)) (.fork (leaf 0x17a2c45682d) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca1b432825) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x20238460881)) (.fork (leaf 0x1ba2744d81d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xb8569236)) (leaf 0x1ea2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(bitC h 27 1 5 (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 29 1 5 (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b21e42c857) (leaf 0x122894))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x11518d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e635c69893)) (.fork (leaf 0xf61ac3182b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda19416825)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b234464889)) (.fork (leaf 0xe61ac33863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x110a1f)) (.fork (leaf 0x1762744d88b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee19c2b837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ea3cc728e3)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c631461883)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c436851) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x20238440861)) (.fork (leaf 0x1de2bc558a7) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f891) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023846c8a1)) (.fork (leaf 0x18624c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xb215c2a819) (leaf 0x121812))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1b635469893)) (.fork (leaf 0x1d21e434865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x13e25c0f817)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1722844c889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21dc33857) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17e2ec5783f)) (.fork (leaf 0xba16c2a81d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x13a2644a893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1de1bc35867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xba14426845) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be3446784f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x6604c)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043e841) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbd5732e4)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1b617c2e85b) (leaf 0x123896))) (.fork (.fork (leaf 0x10b133) (leaf 0x1da3945686d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235462895)) (.fork (leaf 0xda1ac3282d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762bc5582b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023fc78881)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021e43a859) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb4561234)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca334628c3)) (.fork (leaf 0xc217c2b81f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e2644b893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61dc39833) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ba3344e88d)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c2344678c9)) (.fork (leaf 0xd219c32849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x12222408809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d2394718c5)) (.fork (leaf 0x11e23445883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc4d82302)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f22e45b899)) (.fork (leaf 0xbe15c23817) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da394718c5)) (.fork (leaf 0x15626c45883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c234467851)) (.fork (leaf 0xe21a433849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe17c2d857) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1de33c5788f)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x14224447889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea35462855)) (.fork (leaf 0xfa1b43582d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1da2b45582d) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3346584d)) (.fork (leaf 0xd219422825) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f470881)) (.fork (leaf 0x10d19b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ba3546685d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb5d64234)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc21642b819) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e635469893)) (.fork (leaf 0xf61bc3686b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622a453889) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1151c7)) (.fork (leaf 0xce19431843) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x13e2744d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b632c4d85b)) (.fork (leaf 0xee1cc33857) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ea3946a8c5)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x118a2f)) (.fork (leaf 0xfa1742d81d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16a2744a893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1bc3382f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb215c2a853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de37c6784f)) (.fork (leaf 0xde1a433847) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x72064)) (.fork (leaf 0x14227c4e899) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1121df)) (.fork (leaf 0x20220430841) (leaf 0x128649276))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11d88a)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da39452865)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a432849) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xba1540e815)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e324638c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1722644b889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be3746d85b)) (.fork (leaf 0xfa1d432835) (leaf 0x115623444))) (.fork (.fork (leaf 0xe214427849) (leaf 0x17a2ec568ab)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023c4778b1)) (.fork (leaf 0x13625449883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be3646b857)) (.fork (leaf 0xe21bc3384f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xde19c27847)) (.fork (leaf 0x17a2b45282d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7)) (.fork (leaf 0x17a2744681d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021fc3d877) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb9d6c236)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc21642a819) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15e27c4888f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b2354698c5)) (.fork (leaf 0xe21b435865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762b4558a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b633c668cb)) (.fork (leaf 0x1c61ac33863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17627c4d893) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x138840))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb1d5c2b6)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c632c61883)) (.fork (leaf 0xfa1742681d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61dc3a873) (leaf 0x110619430))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf61cc35863)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1a233c668c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12e82c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c62cc51883) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e6394718a3)) (.fork (leaf 0x15224444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ca38c62865)) (.fork (leaf 0x15a2444688b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c234466851)) (.fork (leaf 0xf21a433829) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2b452825) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca33462845)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1111d9)) (.fork (leaf 0xea1cc2a835) (leaf 0x114621440))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x17e2ec4f89b)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1161bd)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x124818))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1de33c5786f)) (.fork (leaf 0x16228448889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1942682d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xba15426845)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1da3746684d)) (.fork (leaf 0x1ca1b432845) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023c460881)) (.fork (leaf 0x17a2744d81d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61cc3585b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb7d68236)) (leaf 0x1ea2f45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf21642b819) (leaf 0x122814))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239454869)) (.fork (leaf 0x11318d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61bc3582b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7a0d416825)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b232462889)) (.fork (leaf 0xd619431823) (leaf 0x129822))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x10ea1b)) (.fork (leaf 0x1762744d893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1dc33837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x18e31461883)) (.fork (leaf 0xba1542681d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2744c895) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c436869) (leaf 0x134838))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1b235c2c857)) (.fork (leaf 0x17e2c45782f) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844f899) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023846c8d1)) (.fork (leaf 0x14624c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xf21642b855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2b44888d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a432829) (leaf 0x130830))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xbe15c0f817)) (.fork (leaf 0x16e2bc53827) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae31c61847)) (.fork (leaf 0x10218428821) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6985b)) (.fork (leaf 0x1ea1d432835) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17e2ec5b8b3)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xba16c2a84d) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3646b857)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be3446788f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x5b036)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2022043f841) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbcd722e2)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xf617c2e85b) (leaf 0x123816))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1da3946686d)) (.fork (leaf 0x19e27c4788b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xda1ac3284d) (leaf 0x106605262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762bc5588b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b63346588b)) (.fork (leaf 0xda1a432825) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023fc7c881)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021e43a869) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11a804)) (leaf 0x1762dc59833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1aa334628c3)) (.fork (leaf 0xc217c2b84f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e2644b893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61dc39853) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023fc4087f)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c66851)) (.fork (leaf 0xf21a433865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xca13424845) (leaf 0x18620c21803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1922a444809) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc4581300)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da39471865)) (.fork (leaf 0x1962ac45883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21c434867) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca354668c5)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xea1cc32835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3545a895)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1b617c2d853) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1e23bc678af)) (.fork (leaf 0x16224446889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1da1b43584d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622b45282d) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ca1a432825) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023e470881)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb6d66234)) (leaf 0x17a2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xf21642b849) (leaf 0xced96242))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x10f18d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61bc35863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1422741081d)) (.fork (leaf 0x1d22a452889) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b232463889)) (.fork (leaf 0xe61ac32863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17627c4e89b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xee1cc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1a233c668cb)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023045e8b1)) (.fork (leaf 0xc21742a81d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2c45788f) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee19c31827) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc611421803) (leaf 0x79072)) (.fork (leaf 0x14227c4e821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x116a2b)) (.fork (leaf 0x14622c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762cc5589b)) (.fork (leaf 0xc21642b855) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15a2744888d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21c434865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xea1541a815)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021842c851) (leaf 0x128820))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xea1942a835) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc214427811) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x16626c49883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1bc35867) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xa213c2684b)) (.fork (leaf 0x1da2f45682d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12c828))) (.fork (.fork (leaf 0x10ca17) (leaf 0x5602c)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021fc3d83f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbbd702de)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b21642a849) (leaf 0xd259d338))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21b43582d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee19c1b827)) (.fork (leaf 0x1762b45582b) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19e3346584b)) (.fork (leaf 0xea1b434865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17627c4d88b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e43b869) (leaf 0x11de34270))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb2d5e2ba)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1aa324628c3)) (.fork (leaf 0xc217c2d84f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x114195) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023e440879)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x12620c09803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x10d1e3)) (.fork (leaf 0x15226444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc357f2fc)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2f45d89b)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x120810))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15a2744688b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233448851)) (.fork (leaf 0x1d21a433849) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xce12423843) (leaf 0xde13c1780f)) (.fork (leaf 0x1111a5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23dc798d7)) (.fork (leaf 0x110197) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1181d9)) (.fork (leaf 0xf21d432835) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2dc578a7)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf616c2981b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1121ef)) (.fork (leaf 0x340580a012223846010) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc35867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xea1942a845)) (.fork (leaf 0x1da2c45682d) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ca1d432845) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5)) (.fork (leaf 0x17a2744a81d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c237c6789f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b21642b819) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1131e9)) (.fork (leaf 0x15e2444788b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61ac2582b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb214424809) (leaf 0x15a29416825)) (.fork (leaf 0x1762bc568ab) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d236464889)) (.fork (leaf 0xd619c31843) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1b62744d88b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1742a81d) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44e895) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c434851) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd219c32863)) (.fork (leaf 0x15e2ac5382f) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f891) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18628c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11e80c)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b21642b855) (leaf 0x121892))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2744680d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b635469853)) (.fork (leaf 0x1d21a432849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xee15c1b817)) (.fork (leaf 0x1161a7) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1101c7)) (.fork (leaf 0xd619c32863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x112a23)) (.fork (leaf 0x1b22844c889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21dc33837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ba354668c5)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xba16c2681d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e638c698b3)) (.fork (leaf 0x16a2644a893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xda14426845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de3446784f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x6704e)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x2022043c841) (leaf 0x13b846))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbdd742e6)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xf61742d853) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1da1b435865) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622b45588d) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b633c6588b)) (.fork (leaf 0xea1a432845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023fc60881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e434859) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb4d62234)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca354628c3)) (.fork (leaf 0xc217c2781f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec39853) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1da3345688d)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c64851)) (.fork (leaf 0xd219c32829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d2394718a5)) (.fork (leaf 0x13623445883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x11f80e)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9c60b78f4284db09b4570426f860a222c571426d87ca2d3c1f3426b95b2158411342698f061e1c57942679df2140477d42659e5e1664798426391e22e0c477425595ba233c5d388cc82df3cfc0b78f4084a71f0c3e0815884a32b7447b8a3311a1093e54a8af2846705ec11940ef81de056211fc72f047d08061008ad8849b2b6c3f78b9d0fcd092e47a88f715e508c61188adc846708cc56d424989b22d3c26d422f947229041178ae2848f0ec422b4245910e29f450c424389e22d5427942418e821d2c0d1423f8f72209211bc92f02b108d63dc8ae682ef05dc3858ae284671ee41154231916221ec467422f893e14c2116cae309aa137403d84fd02b508ae56d8a970fc908a620e841902b5089e0fd8ad8844b29ec51f8ab2844723e4479815c844325ac4b7815c843f04e409d815a843b23b456f420d877e0eec0ab420b870e0e340ad42099ebe3dba0c7c18f1b99081e0c78dca840b063c6e441f5831e371a0f3c18f1b8905d60ba8ce283c305d467041df82ea337a0eec17519b9076e0ba8cda82ff05fc66a41d982fe334a0ebc17f19a107560bf8cce83a705fc6664181830232da0e8c1811969073e0c08cb2839b060465841cb830232ba0e4c00b194d071e0cb8c54838b065c62941bf832e31420d8c197189d06be06e8c328323064461141ad832230820c9c193182906660c98c12830b30140cc818517ed06ae0cc8bf283532b5444e41a795a2223a02ecad300b90696181888d15c5068e56c877d17061dea0d0c3c502ad067e56f8559063a0de20cec6ed0dde2bca0cac1610cce247432d418f9b8200046e1418d83ee2b620c4cadf009a0e04019812e830f2b741b5802b06e506066558163195905fe6648ccb02f705ec38d8ada82f7062456c417599ae059c66c41199932325c5938c6e82130424641400b8016324c64181750016062c0cb8c930232311462a8c670016065c06e8c930232325463d8c7d18de318c629819d188505d662c8b2518b504666418c3b163a30f2005c19f0232065c62b818b1892065461c8191185205fc0bd8181030e06340ba800b1eda3dac5dc400b80162f1a0bac17517a906360c68bde830f061c5f6418183022ff20bdc17b181905fe0c78c1a8233065c0c580dd0322064c6358c6d18b2316c62a8c45188e30ec61a8c23182a04640c2817f17ea2fdc5f88be501be2f8a08ccc0502322ffa0cfc1970316037463f8c8118de066c6338c55188e06766198c2b162a30b20cdcc6f18b22c8c62d419983322f840af8be2833305fc5f2419798960594626418b81ba065461b40dd832e06640c5818502fe301c6048c0117ea2fdc5f88be501ba2f8a0ccc193182d065e0c88c24832b06540c9818f183106560c88c268327303c0018c10832330740b08c1e831f05ec0c58c0a82f706040bd8bfa8303061c0c08bea830f06340c38bdc831b06340c78f6b1ed22eda0c7c00b178906360ba8bd2831705ec0c28bf882f706040bd8be88303061c0c08bda830f061c0c58f691ece2ed20c5c00b1785061e0ba8bd0830b05ec0bf8be682f706040bd8bd8830306040c28f671eca2eca0c2c00b178106060ba8bce82ff05ec5eb817f03023d8c7b08bae8303002c5de417f82ea2f2a0bdc17b02fe3d947b18bb082ff002c5df417b979a05d65698bc880172b3c5dd400980122dec005417380122de4005416f80122ddc005416d80122dd4005416980122db4005400780122d240054005800a2c0c0034167800a2c040034165800a2bfc0034003800a2bf4003400180022bec001416380022be4001416180022bdc001415f80022bd4001415d95aa2b44577415b95a62b3c576415995a22b545754157959e2b4c574415580162b2c004414b80162b14004414780162b04004414580162afc004414380162af4004412994a6002a093c8a9000d04964528006823f21cc001411d90e2000a08dc86f0005045e4368002822b21ac00141138e4a001a088c721000d043e3788002821b1a84003410b8d3e001a082c69d000d03de34d800681eb1a6400340f38d2e001a078c693000d03be32c800281db194c00140eb8c9a001a074c64b000d039e324800681cb191400340e38c86001a070c6050005037e2ff800281bb17f400140db800e17ec00240d9800e17e400240d7800e17cc00240d3800e17c400240cb800617bc00040bd800617b400040b7800617ac00040b5800617a400040b38006179c00040b18006179400040af8ba60022056c5d1001102ae2de8008815316e400440a78ada0022052c4970011028e1998004813f0cc4002409d865e001204cc32b0009025e194800481270c84002409185ce0002047c2e5000102360cf800481030674002407d8336001203dc199000901e60cb800480ef0654002407583260012039c191000901c60c7800480df0634002406d82b60002035c159000101a60aa800080cf02d4002406581660012031c0af000901860568004808302ac002403f8152001201ec0a7000900e60528004806f028c002403380e20012016c06f000900ae0368004805301ac002402780d20012012c0670009008e03280048043018c002401f80c2001200ec0290001006e0028023000d00660028021000d005e002801f000d0056002801d000d004e002801b000d00460028019000d003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x9dc76341f583ea07ec1918dea83f70cbc6fc41f5865a381a0efc1df03ea0c8c6f441f5865e37da0efc32d1c0907760ee81df0646379a0efc32f1be907761968e0283af075c0ee83231bc907761978df283af0cb4700418f831e075c1a28db083af0cc46df41d5840e07541a28dae83ab0cc46de41cd840a07341a28dac839b0cc46dd41b183ea06c41a28daa83630cc46dc41ad835a077c0608cc103ad06b61928cec835706ac0ee81d5039a32fa0d5c32519d506660d881fb064e06b40cc81ab0665111678c855d1e3510f675684611d55062e2c3859b0b2e062a19ece851d0e0b9c19e436788ba2b8453e83668503058c140416982d225e44f7443995ce29fc4f88a64886f154c0b68503072615c2208c40f16aa10420cac6bd0f5a0652206c41316361032004c861001229244ef8ab884930924571426384c62b7a219c77715b1109e3be8ad888431fb456d441f8fd62b6a003c00710d1106e3bc8ad8882f1dec56c44158ec62b5a1f0c3e115c110160b68a548807253457042e980020ba21fbc0030c9d0fc60b489ee87d3235c56e43e791aa2b721f2c8ef15bd0f8e4758ade87bf135457143dd87be2b821edc3e315c10f5e1f28ae087ab0fa457043d382d212721e8c3e715c100be0af802e83fb07f456c4335800a0cd21e6c4dd15c50f2e26c8ae28793135c57143bd89b62b8a0fcc1f915b10ee62988ae4875f058c37a42e1800e0b821b8c37115b90db61b68adc875b1d7c56b43ab8eb22b5a1d4c76115ad0e9e3ad8ad6874b233c56e43a382e62aca1d0c8d315b90e0e1c18ade86f30de456f439f94d62b9a1cec00915710e665318ae6871f29b457341cf94d22b9a0dfca6515cd05860b0865a8327140c2848af08087010c56e862115ad03060e780c1194232640a08c9681830e3c0df80c1032631d462e81b103f60c9c0d68199066606ac5f78b0917e10e3e0df8c6f18e6064c060cc590182316a1c0c81f172a208a150c83905410dfe1a6835502ad0df606880cd02ad0dee68d87891a390dde1d8822907d509161228ae286eb00cc0ad437395ca2d7c29843338666300a132c2651e690dbe1328f32837f06fc6464327864e30ba0fdc1fb187d0dae57088871386251a1b4c8d115b90d9e570845f08ca2b74443894e860b38d41c78e36834f35ac3fb8d6c822b2b845718305022a04940d343619d0a25c4743435b91ae28e456b435195ba0dac04b836c868b369c0bf8da4867f38d447d8e36867b25ec57943378fca2b6a188c6bb10390b76418881e85ab0c7427a422b95ba0dcc583836e83ff13cc5aa84f08393088c188815c838b07fc56c41af92da25a4579419b95c60bec27e84d8832f040c58380fe831729a448a8ae083032b6c345822a82ff0b5442e8ad882ef0dfc56f41758aca0b7209ac15f0c1104260bb8ad6820f04bc58d813481bb106c20b8af081ab38d41cf8e3680170cdc19e817502fe06446638181038a06bc00580dd0316065c6538c97195231640cd810718b2325c06a8c2a820f30cc623810918b2325c0838c3a821331546218c5318d231ec0848c8e835f06bc63181c9023231da0e2c1c90232071463d8c91001632a219ec32519e10cde6818cf283a30c94677419183a20cdc0df8c910322071463e4337994a06fc6458c83194632645948c96837f064463c8c770336064e0c28c5e832306140d78c64830b06fc19b833d0322064c1998184867b0c9c618433783f63102199cbff00b23002198cdb3000e36d2197cded000a37ba196cdfb065a37ec1a38dfc865b2b741968dfb06a637f2196cadf116e37f2195ceb909223ada171cad705c62b8c7888a3d1e250b8e78882b91e2509961328f3105a23cba132cae304ca3cc41718f2e84cb099457343299e9e05cc7a841c79eae00247ac41c5835e31a40e381fb031631120d7c1c506520c9c0d7432983f6310a193cc2b011630b2192cad719ca1cdc67343239bc20c7c6ef432195c6127c116429f9ad60a7c6b641fb9876028461e41f79c5e390c7228e351c6e38a45b08e1e80e32b640fb807103f50c4644088d6861f26fc4de8af286171fd43f9822285e7000419f82f305d10c0e77c85071df50be657082f91752253217cc94515c10bde1d783a502b50bae56c885f0e320ada173ce851d0e09f44c18ae085cb2b9c5318ba914d506861e081a084b7019c031825a85c7162416fc2d115c50b7618e84ea85b72b7c246805380a60de2168ca810b1a2b9a0c3cadd06e6061c57184dd09aa027c16842d9843e00ec07e42d180f6056a02dc83d15ad016602d805915b10b3e27e84ff02b50b36484890f02b90b26039808d09e10b1e4a38ae08587286457142c1907220f4235808901f50afe4bf898502b90aee12d8b1104bd0ae629f8ae4856f1dcc56c40cf8136033c09842b5862a13f4158c4f5166a13ba154c9cd13ae2bca02dc05b0c822b7a151c79d0f422bca11bc931046d0a8639987c1103d0a3641c828c84cb3cbc7988265150a2b82143c559050d08fe41c823e851f21543dc8822851b1cbc353885910410a2e4018af28513348469b4287863a0e12142c94f15c1093e548824e844f2b641008b35044d0a0e39982818dfa1bd213fcf2102da3c8a13ece85083e3a1a13dca91152a092a13cce591cd909de76181691d8909c679d827084eb0b2c09742738d62208a0b7c16f1e89)) (q (ReplayFast.packedGroup 6 0x94a2dece2115be390c72285bb860a16e67148e091c25091e22e82468b6f346c3ce8ad68b6705bc1b782710b69157e45888b502b1002e2a88cf30b66002a2aacae51d9e12cc76845519972042465d4445888a2b9229ec55115c214f42af8adc887b10f42aa8adc8b6b3d340e345b38322030201bc039006e03fa2d8c31d0b5b15642754049809200c4017446f945628a40ae446788ce11bc57845ab810a14240ad440d862a106420645a79932050464b45a590fa0b0a06fc0ed01be05622d0c31d0902104a023c031008e00ba2cfca3b05730ae457142f585ea0c62093c369024e0e9218cc31905d1167616782428b371bac3748af28b3313ac27983150102056a2c9cad90f021c5c0d1454995ba088c2a445458a8a0fa22b1cadd11f2158a1cac39502b516362998af08b131e040ae421b9a36086c68e458382fa13fc121457f9ad620046b6457b86f634241a241ab9cca061673c8e8e8233061408c81aa87cb054417042098c6a0f920ccc209008606622bcce131c5115de68d879b1a39009e07f802701f502165708085083a09b22bace85085e3a1a2b8c4ef16a613ca2b7cee11dd90c1e57081a5159e0c1a2b6c0a1066d15ae6a08d488ad3020c0ad4105820a1fec125816915e5159e6b588051ad90afe74282bf1d0d044e20f8113066d03de14280f7058d0f8e18d84ea843b2b7c1f18ba50439158e56e861b148214a22afcdcf04de37422aaceab08e23ab22a8cdcf034a374229ac4fb0a69153637b83ae8a972a5c34581810226107a2a4c15d039222042a2cb7f07cd150e1d781588a830c6c158453f82ba088444b896681d739f474940e581d60394213453d9b9e0c046e845379dc63bc477f453589f22bc2298c7f502b914ae6a48d5e8a530da45cf83a081cf0e9407383e88a4f2b7430e8a390749145641c851485bf166c16f451d920a240c57940c595c22a341b540c3818603140ab4301834a0c04570451b8b4616bc1cc451789d610240bd80a10499145639788288a132b8417e841907a9135611187ff09a9141e40e8b931045140e39d873902b113a656c8a470f0e10ca086c7350e660562085c10b021a001a1b8c4a50946055a1b6c36d169a0dc20e4c1c915b9139e014802d020113961078215045112b6259849f095a2b8c53f81be85a3162c16881be89c70d0c062803485e30bc417444e185ea0ba226fc08907c10b46168859915c500d601a81bb005d1376359816088e311c44e18ae086b30d5c1ac815689b72df4021846d135a03ec26cc08915c1135e4f889f302b1135612587f9044511b626a89b308da2b8226ac9b915b906960d2888915b9134e7498e9504fa39e472d8e6489a31cbc4188824899f1cec35f881c844b13ec2ce84f482e726d40b988430449131e29d833b0771131604280fe892b3b7c77741fb9da63abc0fd4323864639ea23bce611cf511ce7308e7488d338ec72841b183623892231ce0f1c490cc67078e2a865b0cc419644619ae2361222acd711b15113e1718d5a889b35146ad44499a8a358216ec2dd1a6d111e67c8d128397072c686434599f23432199c33308ee3a72199c32f08e63a32197c32308d239da191c32308c6398a191c1e708c2394a0f3c1d7068a38f20ebc1b1065e389a0d8c3230362075c0f38dd686470c8c70841b1866606c422a8d9c86670ca42278d8686530c942268d72864b0b8c2248d5c85c70b8c2238d4685c70b741998d3885bb076c1928d2283b7072c0ed8d0e8397074c0e58cfa85b306e40de82dd15ad0b5e00a8013017e0b62117c22f15c90a0e0b189f30f820a0a119c0a102fe08ca13fca9f13f108f6556889e83a30b5c11e405f892a017a0c2c18503a106ae0c28c8703560ca464f41d3830a074c1718c8884cb09fc132447d88fa0992260cef71e0912fe77a8f04897b3bdc78144b79dea3c0a25aced91dd112ae76c8ee689533a9c10344a79d063a62250ce811d3112767418e9689373a0474b44999cb239ba24bce311c8d124e7198e46892338cc724448f83ea386a0c7cd91031d121e6c9818e8907359c6be41e19ad235fa0eccd3f1aa1002e0058d2e83a3321c0e9418583a2061463041d198ba31d20e3cf47038d06b67a38f4a8183030468b400b8182002c68c4191835a33f2060c48303a207840ec80c103223312241c1ad1a0111fe0d68cfe838f3d240e3416f9e7a05ba132cf2d04c90dbe795836e84ff3c3c13f447d9e1a09fa193cf0b064d0cae7848326840f3ad410342059d66081213bceb104ee0cac75e427784ee3b2223bce8908e739cc234ce5f08c7393c230ce39068b388c197c3231c1907d66ee81f483bf376c0ef41dd9bb20772196cdd503ad0c8e0f3832d065e374c1918de2865f0cbc6f8432d865a37fa0c7cda3031d07566d081d4839b367c0e643319b3606c20f3c45503ce0cc46cc83451b510cc61988db688ab360c227cd6f089b3564224cd43088f34d4199cd1f064b342c0edc1cb19ed074e64e81aa83970ca419281db03a632f464d81ca864b0c946744329990a0b8e62e8c7083332fc40cc420997de06620e3c209038e0ca47aa41c7838e3d72104c20905c60ca47a942e3838e3d6a13fc27f1e3e0b8c78b427f84fe3c9a193c3271e3a0b8c78a432784fe3c92103c20706563b02103c2771d990816102832b1d7d081613b8eca83f707ec1958eba83f7) (ReplayFast.packedGroup 6 0x18dc07446759a361e7c68e459f9c6a241c71b446f8a2211ba2a3c5470b3e2b721cac7a30239035671a8e3701aa0e52213c427082e01642ae83788ce710541d4cb7f075119c6416883b15e519be31b8785086519b6002815c88df143c23745ad8b5a15642a1c07509e902de05980b70e5a1bf438c85428cd727cc1404669857a20920bbcadf07062c340bb46639c6a0b3471b466195be159402b83788cbf04e4318465d875e05ec38c8ad90aca13aa32dc3c7073109de6cb82bd1b29030613b80c10cb23442060c0c11a51196668d8d1d1a122d0c683460b9c9a0f1c725454389ae150a26dc2df14fa0f5a236c2df0ae60e7a1d0cadd0742136c1f44099935a11b4305809907c1195e35986b702b1195656f805709120de20b0c66502c1194e0ba8565063a2dbc27646518d4e20a2327c62d0aa33a3c74883611ce211ca10cc91b0aa108461088219045119366b582991ad9192e57083d1162e0f5230acae30aa329f421e453d90aa207225ac5cf15c907860f08d631aa90b0e5718a7f058512ae4d6891b134910f657381bf173a0e3a199c0c9103d0416401810484df10f41374207840e09ba0eec207095507360e681dc84ef0304695426f84de12d20fdc26f1dc907d613b8e8b1d4106660fd853d0332154419941df83be14f40fa8e1c8bd7077c70c45e583be385a13bc2770bd5081675282048bbf09f457082bf0f2a1e4419e454b8c2a2b9226fcae10b2e137a035c1eb00d5143616585de89c3120419c845689bb06d42f244c78a962b6a251c7ad0cce13721a4c4c715c900d61a4803486b7128c18d84e086830d6c56e4319869a0c62178c341095e0bc2181cef91df60c0c28641f983f22b622f4c5e915c914a62948adc85e7128c1e0831b05e50db61b68adc8b6f16dc68e444788fe111a2d0c3b10b41192654181ce8c8f2a5c0e74645895e12c40ab46438f5e06fa320ca7d15cd145635888530f72145231ec88715b90c6625783188c733a8c10246358c7e0ada20dc91515cd03a63c2841a81c703a407184268a4f221c293413182622c2c0994633887a12aa318c083032d18be747862d8bd63a7c13b46279072189a315ca251df50a8e68d82a31a3909d602b82748b131e142c446298f6e1ed40ac45d59db63b8477984c1088a05bc2da827106de1754195405b80b6189e4108b9b103d189656f833f15b9188e71a8b611c6d17b624680570265174e39788531049027604e825b02b50d4e427882f10450d1e4ec89b11349097e40e8b89104909661a9834715be22dc56e41538a6a053c0a982ce80c30964030825e8b7b2b6c6aa81a71abe35d229bcad70c3a174a190c55b09e22d5430741f798de17b20e0c48f1b1a125c0ea827903be126c70b843d1c5a12ac72184b71cae1114734816f1cfa16d474982711d460dbc102832b04de14da0c9c1f70b7904fe571859705fa0c8209ec13d027e064c10f406b80d600740e0458d8a721632093cd7b1aaa357a072c369024e03940ae457f8afe159c0ae450d8a1a2bc226cc9ad09b1188629d8adc8c3f02e405d81568c3309bc7714617935a136430546158ac2131a308c55b09d5183e2ad84f28c1b1afc35e815887b72b8417e83da825b04ac590812c8c1711b44d683d686031afc30141a58602069456e43db95c20f5458983da8c13025c1cb815a8c0f0bf40ad4603816a02c4301460590aa0cda237c46f0006056a301c8310c03043440f45ff800610a40ad45fd830613aa0fecad903fa2c2c0e24101807611ac08045fb8e6e0ee22fcc39b15e100a6014801f03f903e641e8839007603e22efc17f0bbe141a2fbc03b02b51696571815909ae16922fac13d05c1133e42984ce823b214c2684039825e00e409540ef81c2047407745f39c3e2b7c71f8e41067e382c231425d82720254098404181f6010407e407984b201e412e44ef82f613ba2f8c13d027e2bc2178c3b306360bc22f7c0a302b517b62d381d287bb2b842f683dc8bc72b8404485e30b2e17b65b183e08aab059c0ae44a996be091a21ec43d095107ee2aa843d03f509de21e827688ff154423f432d8a7a0cb20eec53d03b90ca62a881990652362a0efc53d03bd123e29e848e832315440c840c18aa203020ebc5510a7a06640eb41b18332154429e81b0889f15440cc844e864b15440cc8324865f066429e8551065d079e0cc85510a7a079c72841cb833215440e5447d833215441948d8485bb15440cc82dc83b715440cc81da83a715440cc81d2823315440cc811885c715440cc82e31ac1076600581d88647154429e819906451116222847c84cb11141324327888a0c9a195c445065512d62aa84b4895715542554205887a0812103c43d1d52081a2f5c5551da909be2aa8ed6836f1aac3568158834b06941378ae0836706cc0db81568bd32cfc1dc45e79242248c0ac45e58ab6060c0c64201817e04c20fcc1f9167a0802136cae1076208a4136442b9ad60a746b64423884610ac57845e395c202242cb83dc8bc32b9c3dc8a970731177e3dc8ada8bbb2b8422e826c8bb732643738c9683572b8472e827d035517663dc828f10aa2e4c40e45d795b2216421345d59e023bac77645d390820e9a2e8cef908de3bea2e3c1990aa2076c14482dd06f634221c4c38907162bc22e1c9d113491706044808b058d16fe07e8b110201094e41088250d6e))) (q (q (ReplayFast.packedGroup 6 0x121405f86a48e3b121405f83b10d491c6e71486b48e27135c21e41c7813610420b7c16f038d1c0604a813288ab115438081cc8e23022c1b544879d1e08121b7c36f0409093e2f58e2c815728c412740a5814a02aa05cc0b9090d19be064865e83cf1e8c0f387ce8b7b16f4340465b8f161e34579464f82320d122e3ce2d0b67390c36444c188ee193a243c09b026511be365866e871339fc749432d9a823554196429385260a441c443179ad635b414f865a83f73be42378efa819707ec2e38ef104ce3bfc2608316816f032c3de80b683bf121c0ef418f831e077a247c487091d06b60c7848e82df05bc0d6444f8b66113a365c5b31cd51b262d98e688183030436541d59b1e07522bfcd270d91070600581c086ef11741bb44278346109a1e6c57f15c103de07b8ae0844f089c573421984322b9a09fc019002a04fa11dc3cd0475137625989f48423032410843b389ba2b621adc3b306b50dbe1b781aa818b117406245c3935a170a2e0c5f10b822bc2100c5f10401181656d868b0c0911f610f812e865b11f419645218142107a28fc51f1df10ca63198e930a41073619481cc8e1f0a24224470d830a0812366ce410d991c2e35388550de51c1e0bf88248e0b087c09840ab81562bc20d4c31f0351116e1d8845b08ad1a1e18a815a82570c74095453d8cae14f2251c68709450fde31b83f687cf220447983e68e03069c6ab46a182ce1b42332c4850d41188e42a83108b6b07ec778459f9c6a38dc2cf85b48be71b3431185f28b4338a437742c793821994163895116d2168237fc0c9018e20722c7c58f0be11be606482ad10391bb624286ec884b3a147438425085a2bc237bc15102a51bd66c681d48a1f3be42878efa8de71e8c41988228de3349436446ef9c7e1b321bbc08906ed1bb604d84088a3f147c77d46eb8512352a374c289089915567428e870aea1552373ce151c5115564c285548dcb39e435ace3f0d9a39922bfca7d0d69001614e80050afd1b166a58d550b7a357c36246e39dda39947708e790c5d1a066c481cc8bdf0a246a58d5e8827104c34085ee8cdf39f425384d30c66148631c84b70c323bc477f831786560992174c31705d104ae340820a819b033404d812a8a3f147c290815a8b272b64429859281ef221c53e80f68c7719bc56c436f9cce39e42a8836f1d1d014604a8130806b014405d8034826b195c0ac863b02691706162812e88d30b7c2e041b18362075c23486e1860a382236fc46308d1190e5738a830c851b5e3dc85d28a3b38d428e8e368dab1ef41d7c719075d0f2e1e58ae28da717c40834327864e0992368c57502b610a674284291d0d1b3e15489a48bff3a1474385750bfe0afa35ac887058d0a766b5829d1ad91a7e0b2815c808b00c4022460b836211a22eace85084a3a1a2dac8ff02b90dbe13e8e5a84e30dbc138405d80b20172245c48b0b690706305848b03810666305869f0d6a06622e3c48b0ba9126635a869f0b8d11a6305846886531a7c35a8328889f182c24c42798c1609e20d8c69f0d6a06c2197c69f0d6a113a192c69f0d6a0c9213bc60b0d6a1a7c13b832e83971a7c0e5447d8d3e1ad423e42dd8d3e1ad416e41db8d3e076a08cc69f02310a2635a828885c71ad434f82e283b31ad40ec400b8d6a002c69f8d528647182c35a869f04ee0c8a0b7c48b02dd09c624582708d9b182c72a46cb8d6a34f2364c6b51a7516ce3058e568a630b7c2c381be808b011401741e78fe614c20ebc6b50c161a7c0eb846909ca079a132c48b04ca16ca363c17b0b611b166bb8d4108991b0e04b815a803f007c1c246c18d6a1a7c67982dc8cb70a54578445588aa0732113c1cf175a196a016c021005a089a265c4c909960f8235ccae712361922272ce1f0c463882245cf370b5e3ce223ccd65024d0b36167803908f2122c29a42a784460b3456f8559069e0c742408382842305fc153882281bb139410880dc853b0a7414c815a8d6b34c469983cd8f762b6a1e5c3cd16620f2a357c47115b91a4e7768e8f0d251aae22f86a28d531864778446188c20cb2352cb5f08ad178e23585e28d471224350c0bf08ad07de34f8c830b4e076a0e9c69f03a607da34fcc590192316a34ec5e51c59176e3d587ad02b10a4e10582930711074e0e981190bb6320a2f1cae105fe178a0cdcae305f6066c59883cc8d2f025434b4555885225fc2aa460795c6056c17e822c866b181c114833502b51a6e4198380866b0b3c19a42f79c6a0bdc71b4699839a35d46c44697885e104234ac3b302ad1a4e3168ee0871f0e3c1cc469184521034207868f812a056a1eac3e100c60f520e6c2770399066613b8198865b09dc19641d584ee0752243c277090d063e13b818e83af09dc0eb41b184ee06c20f3c27703cd1a3618e8262871f2e641c743478d520d1a2aac55502b51886459862115c90c3618682e881a30344028802e838309dc6a781e11ac6063c2b581c08d1305ec38c861115b11a06209803f0811168e2d185af073d19fe2af8528832738bc0c9467d95ce249c1cc43bd95c605c427f83bc8b6b399473f84a70c6612dc222816f0b6a09c41b7832b1dfe3bc430c86391d26134c33dc3611ce115ae6bc8127034e15aa33cc057020d19de57387b9152a073a0e4cadd0446072430d85288a1f143c288815a896712cc57240e995b2) (ReplayFast.packedGroup 6 0xb4e22f8ae705a61aec25a85d885a72b9c2e7808f0bb20f1c06484e0858f09e424d428d870e0e34146429f86260e1c1c2410395c62b7444385610b962b9c53e83cf053e015c2468adb0f720c743b583850b8a173c2e480bf048e040c49186550bcd040e323843d039e12cc4f885af09ea16b409e809f020617b433c810d012a1434163815b01da00ac1b585be853f0a7c2e58ae30b9e2b6c047cae70bb2023c35b8060853f2b742e58ae7079e24842e786570bb22b6a14dcd6b1ada0a7c14e8295072e17e2149c83b0ee90a3614d829284330b4c2f841d1910e095204bc19108fa1bc40e980971a21064e49b893b0a8902b63388414814f2b744e0852715b902463538c6e808b0d3c2b08057008a12cc2e58ae7093e2b8c53e80a715b610f41e38219091a024418e84b1070a0df41ae84e0814f2b9c5718a7d0966029c573892315ba2b8c1e785e7063a1952053c43d15b5025e684828d18dd023e35985d8808b158402285fb0b962b9c56d87b9063a074404b858309720c8427a817b0b5e02fc04740978ac201142fd831d0902074402b838506be382425a8d81190604643978d0908fe1d7c56d8d550182353c6b1856b0dea179400581e1035a2b740538eeb0b9202b439a85cb15ce1ccc2f38f070f723ca40d28ae31db629f4030877b039e39c42d784f50b5a0b1c63780bf0b4e04f404b86c10bda0b1428686c5012a1094304830303250c1e4e0861d04a9074618e8045096a15842fd87350b962b9c39985e715b61ee442a85d90d66018457184b9064213d40bd85af0db60cda030cae714fa1c4a022c06115b61944022409390721de2047c48d00ae024c10f80970bda05fc2b6404580ae1584246831d0126172c57381a5029e2b8c2c18045091a015c10f80bf0bda19e404a850d0eda26643b04045863a1584112858300ae1584246831d070a024c10f80bf0cba02e42f6808f012a0ffc3a9815b0b6201140e8423b84be207c0bf80c90cfd07460c181a0829f015c2b0848d063a0e1457387b914fa0f640e7843d096a16bc4f885ad043e02fc2f68679012a14343b6860d15ba040e246821f017e17b433c8247012a05fc0ad825f104a00ac15e80fd0e22040a030c31d0b962b9c56d87b910aa0f943288561090202fc3358ae30b06018417d845f09c61db42e7874706220af427086310b9217140d0814d029e060c0e840618b962b6c57387b910aa12d418885cb15ce2b6c32887b910aa0f9405f866b15c612d42ec86b30e9a1d1c15e85610b06120418e85c90b8a015c36d806101260e1410f823b087e03f407f802b0ad108ee240831d034a158422b84650d56043c0c083370b5e13d425c86fe83a314d427840618902091c2b08583063a172c5738adb0f721784298851b0b620ad427a8183098612e437f808f078a0684183875300920c240ad81d10476018237fc561090211d40f183b88cd70c745738a7d07b210f425a89f10a7919462e58ae715b61584240866b0ca2015c04986888d572b7402b84810ac20c740cf874f0abe1512344c057123612041e385610b060c74112865d070919fe01c8375025d197602b8481017e087c2e485c508ea17b42e080950736056a328c5cb15ce246c24083c715b61ee442a86ff08ae117c2b086510b962b9c56d87b91752248448d866b10aa12041e3891503721d1c2ec853d057a032423a85c90b8a078c2d785a3021e1b6c19b46518ec6172c5738adb0f722ea4490891b0cd6160c42a8481122a0f1c0d286ff0b9e115c3a385d90a7a11943288a5d021e1b6c19b4651863a15842d184f50cba104c3a8804f04aa067a1f2c8390ca1078e18e85610b0616c427a8517082607a40f18535052a0f92335c5cb15ce246c1e3892317521ee42b08ae3063a0f642f386ab0cab195456e8a390c261d3c33f43d98cd627cc2d18688879f2b8c51c86fd13e609120c9c81b0d7a36043408e13032638bc1e78491089e126a1e7ce9b0c6612dc222816f04e20cac77f8ef10c3218e47498e7d0d92396c1e783d90d451dee5738a7d122a2b6c323cae70f72191a3bcc1b7103d084e109815a8eeb26fc3ba464995ce1ebc32446e58c5a1b9474743299c26064c71786c9092239f422784a706511dde06184568eeb29e41d1477380f6095a3b8c17d043d1dbe41c86a710411db60ad820b009e0e123b5cadd135a1d823b2c1b910491d4e0dd87528ec7151c1dc476195ba0de41c288b311f6151203ac075010207f22a2c54515b90a6e14d829702b51d7e23e8cf28ebb213c412475b9e0e0caa307c17d0c1d18ae3158ef88eb3020c08145db857a20e407d457b9062176c40f447d888e1bc42bd857e812f11f4049c093012e0e123abc17d09fe15c23aac1bb02ad1d4e0da815689c70154271474f80ae122432a88fb0709083e107821502b51d363d788310e8f207c5c5882486670ab419947458d62207a3a1cd7503a91d0608c81d319061c2c63745c78bca171a31ec1d30c791cee2f88af1058a04da38dce791c2a1c6a23ac45908ea1a922aec55d15c91ce663781f68e5b390c227432f865a0cbc3964731867e382a396c1a708c118f622386f0869718f41d242e986960ba2395cadf1c3e0cfc36f416581aa059433142eb95b218fc175853c8e53117c270472795be388418285a08e4b121425447238be203fa055ca3501551c861d8845d0e3f)) (q (ReplayFast.packedGroup 6 0x8ac07a8add08ca221c51c83cf04aa184c2f3412795ca173c6c085cb1e5217242e28f071242248c3dc8ad719e604340c880c10016070442a853d0bb21d341f28d4118de35340e981e108fa35246b281270dea077c42a891b0f722484491810d017e156c48a849f0b06099c7758e9b1ce22ea4242822b0db612a456e8e091cb60cfc2f284971c5a09e472186c91cfa129c11d85ff0e2a153452e811284773a4c31c8207096e11140b7827106563bfc77886191dba0a0c37e8887147227cc0bd8a230a02090a0e0c91b122a2b941e380bf08ea0644060855b093e160c1338eeb1e0e3a6c7388c83090a08ac07a81190952014456e8e0908ca11f472d8149067e0c840bd8d5503822b7449182831472179c2af86130695070676e81c11d0a3a1c21486d1085a087c02585c1020e14cc0f4837284570f1c05f845f01e9088677f821b8656099210cc5cb05c90856573891b037d084e192845480a304e402841e793ba1a0c4b340d182ae0d6406841cb9906169c0e541e58ff613520f1ce090e5502b656b82690e5e02b433883a8815b2b5c39782690159073668d8d1d15ae0dec56c821b0425053e3dc839882930b3c29a804b058a052409740f59236121435240f3917a1832065cc6f1906169c19640939dd6032a045c0f301ea001a024c1d308fe3444378834505121b146a081cd1aa900be1a7802e80732b7451c834a805f024c24f802f0b962b9c02487af1062024c2b08039009200bc2e58ae715b620c41ae403980ae1434246808b0c9216bc3ab80bf007204bc09d821f01cf0b3c18984f4811724842e789230c010116086874c805f03242e58ae70092024c0228561011600bc56d408b95ba14ec2fd822b070e022c2fd85cf0e99022e2e58ae700921ebc41880930912022c0a78649043e16bc3ab402f8192172c57380490f5e20c4049856101ce03242e58ae700922a0c41880930ac21aec3598b8b005e24842e7810d04a500be32186490c8e16bc25a87570ca60c743a6818309ea1cdc399810d022e013c3b18349063a12040cf838511f6157c29483e90086270c01781e281cf022c02b84890c9216bc3ab82b5063a087c1c28225029e039c2fd404f8902013c02a81a10825078e0d0845682a305c427f83c881872b9c53e81e28093172c57380490186143424480930b8a02fc12e86790276015c2b0849f063a0b3c2c1822509ea0e1410f85a9072617c2066c8b30b85030e02485cb15ce2b6c25a85d88093024c24f80490912015c0648093008a15841748583063a08941c280e706e61d4c2e280cd0172030c0f28437043d047e04d875281cf122402b85330a7217242e085f107220e5c34781308187033410c80b8811f030c18b408b8912015c2e58ae70126158418485c50b92116418e8689044a0e141c985c08093172c57380490f722b6a024c08f012615840f380930b962b6c1338eeb1a821a9c63781d308fe03046a68d551ac6023c0ec81e10d763a6c3598b8b0d6e03247948ae70ac201240308edd0902160c18e8247044a396c04580e71ce23c1c25a83b90a9633cc6c085c50b9214cc704847d035a35242b58d5f0dea179408f85d506521a046ba805701860e12045c6a70126172c04785610ec6012435d80c90902091c72d8adb063a08942c186b30d6e018476e82671dd6350463781d308fe03046a68d551ac607640f08e9b17163ca4573847508ae173c2e285c908be11946c08e09011606b47388f07077233cc299858d08fa0c5c1598d490ad6357c37a8d750bca1a041948e850da217fc027821502a21cec16283f905c2200428b41e786922b72061c391053501262e58ae70ac2023c0498adb04ce3bac6a086a718de074c23f80c11a9a35546b181d903c21aec74d86b30d6e03247948045078e24842e785e71752245418c810d0b8a17246c081631ce2030c23a84810b060c741ec8e09048e089476e81ad1cb63c1c1dc8cf30a6611f418b8d490ad6357c37a8d750bca1a0419486d1009e01240f38156823f350463781d308fa35246af81d908fe03046a681e11c1206b477583171aea1a041948e850da20fbc027873a81cf060420086c681172b6c5c58ae7098e06042f08647152e1a2c0bd810f05be107c12183b90cae12ec29a887b023e0acc14a80e704ae08840458402811f172c573808f0f722b6a0f1c4d7037d023e0dc87370e8e0af40da81bb0d762e2c35b80c90b962b9c049804515b6078c047848103420c643a984570a4a17142e48459079613e427d805703cf026c39d41e3878e179c5d489150b8a172423a848103c616bc2d1810f0db60cda0b0c70303cd053e02b82750e0e04ba081c8390e8902ee05d802e81272b8c08185cb05a60d7c244805715ce29f42b0831d070a0e1c0a78387063a122402b883914fa15844918921021a2b6c3dc85cf104a024c36b823b02fe0f642968070829f053c259843d15b5053e5738a7d15b61ee421e814f039e27c44f984b5021a06dc28387d902c10d8e42a87b907c9030e22f80c309c10d7e16986a71072172c5738adb06bb12d414742d395c6172c5738a7d02060b4c56d87b906ba12cc0df845f06110d76246856100ae2b6c18e8385070e2b9c3dc8a7d08be02fc18481cf029e16bc2fd85ad06c6087c2df4309878e246c3514303806e18c4032840a85a72b8c08185cb05a62b6a174c3c105d1) (q (ReplayFast.packedGroup 6 0x3e0af800f046e1dda307c461039a1ba2304c70f088e17a2302c45d09bd180e679806a8c032b841d885aa812f01ac04b8c828bf3141c56b40dd95b203740fe44d189a22b722f9c31d091a014a2b3c6f50acd014e56f837f00a6055a2f5c3450dd10fa644389ad07d117a66aa86e88bcb2b7430e89b706d10a3e35d828e80d701ac378857f0cb2193a2f0c5e31a2215fc2ae8cf50c9d154656b8cf306f618f20ecc1d90aa116b672286c88ad73914365444f9c8a113a262ce430d9512462f5849088ff17ac717444d8bca1242224c5e51c5d07566bb81d4888f35dc34042138426353221bc2131a9d002e109800a818303046a6432b8182353a0f5c0c10015074e195844882ab0cac22641478656352a0a1c1d3088d04660e9847e80d70464223405f837a1d9202ec1470286055456e824b1166151200ec1eb003a01ac02f805c83831ac421b404983820122074c0e915b1070e0e18ae486830d0456e41b383662b9a1ffc3ff15cd0b0e1618ae2817b02f4262438f871e2b9a1f2c6ad0c0502460488c82831f36041098adb1aaa16b43a0818f07ca15aa2a8c1e10aa2063a2b5c56b0de9170e109800b0bd217842e145e99a9a07840d68d810b9e2b922f1c11908fd170e6a08d81035a170c56d874107c917862e78ae48a632b6c6aa81a70a61170e0058d4f03c115ae6a78d630ad516b66aa8adb0016120c0f081a71a8235321d5c3ab15ad168e2e58ae483c7078c56e45a18b9e097a210c67315ad065e0cb86af01fd1066570841907b50a6614c84208b3b1204254446f95be2b7419f8e1f1c1217947168e43089e39c47098e290dde11ba2ccc6a70bb113ee39385f30ddd070e2ad84fa80bf017c0e144638dde1b3427284628b1711841fcc41d0cea00121d6cae108d60fe2018c03102ad060656d885f0e3206021d5c3ab07590d6e358862686af0d5c1ad43a78c8a16c2074c63b171e03a2058cad7016a02c451c8613074d161e24280bf00a116164008ada8adb3a144bd8e868ad32b9c48a86488acf388456f8491092e1b842f242218c3208822aecad91a0e0dec07e455184ca1bd20f3c96f03cd135620984f4892714ec57244918922124c2728e2c87cf0ad4571434583a60d12145c3e715b9051647b88f5028a0a2c26a451b8d621bca1a8c21f027a0c5415841378272025409b43418a360d0207ecd110de1008e01185990389010607e83510081153609e81308a9715742ad8ad90e5e10ca2a1c72f15ad14de2e7881c82e705cc12545319ac635e2207c0250825019e56f8e1f067e168201ec03d00ce103a1dacd1b1a3a1e4c3cc8af2844f0f1c1da822686c704341b1436d8cea0db2293c7b9073d044e56d88550d16044a236c5af08d9142e31a8ad88a132b6c3dc860487eb2b841d88508861b2b5c39983f485df0bbc18640938c7218b41038092827b04f4282850b0be1146e5d0836887b324bc498810d07b113ee24f837284433bc425e822087572e4c1d544e38bc62b82078c42101e20cda122c24515c90cce0c18242860f0c1c56e42459242248c3848a7f0b9e1ebc418810d0666207c07a846504562b7451c824513e6135c07784d0848b248c490810d0e8e08ac56e8485104a05fc12e85a3048a12ec56c85d315b51346309803886eb1a144b7896686db15dc34f81cc808301041ba836c88b7121422d44c795c2117413644c595ce248406144c385be161432344bb893e156c2c182b50652087c25cc04b020d0b0e51c82c286130c241eb44b595ce246c06144a795be123418e8660863f0c7c3464499893e167223ec0bf0b7d0b0e1618ae2874f2b5c08683a688ab172c5734437819212143524381808e055a0cfcae70bce190a0a9c153033d0cae24c8ad682a32b8c1de8b4d02a106361c0881f10462b640bf8057031a1cdc56b42dd8ace2b6a0c5c58703162b9a109c0c1032233ca024c2130091070616e81c081a31d4c06841e585ba0caa043c08715c105160a281e481eb0f1c07a415182a22b8a066c911019910b6358866e883f15745264293947e0a4a20ec015002207321bcc01b002e073207dc04301f500961c1802506f1105629d85e8874728dc53b83a2829f053c57344038aa20812095cadf02560c741c143a3908a0e8a193cefd1e520c9a200c34f07e50ffe3d78a7f073d0fe657082ff09bd054e1a78ade829b054c37b814d059d0fd656b86fb0a6d0f8609c84c480ff2b8422e807f07c10f460d283d080470714011818c810f021c20e83d687e71174351420384062b9a1f2c75f15ad0f663d783010af5085657389270407191c5d685e0836729f410a405582ae06cc02a8202833f2b7c240819e87ab0b7c2c5839e857328f415c43af8a8613aa1d4c54f0aae17c21c3c31304ae01f403981f886d70fcc74240e781ce056a1afc31d0b590d76571815b05f608b20cdc4fd03350d663d784d0869700ec09d80fc86570704340432982b60b3c30743259d2218b218cc21f02010c4e037807703f10c26013822885d30fd409842c38e120b0a170c1390e010b4e1ca8ada85130f540c341c995ba22cc0e442758f4a0eba132cd4915b635942b54253802e004404a8229081d091e02c863f033d08ee2cc81fc824f2b940938e1f005e2b5a0e0c1d308fe344437886c4824f2b945af81c1024e2b5a0e0cadf09020c743304127824e2b9405f8ae3078e) (ReplayFast.packedGroup 6 0x29fc1ff85af00562b840448adb008a17242e283b1090a094c0678023018a12b2011c17d15b62b5c08e883115ca156c1f787af0486008c3418074819f0ec420680bf05ee087c08084b902fe146a062c9a107b102c6015804509c62b8a033ce0915ba2b7c70f833f0b8d011656e8adb15ae047457283ef0b9600ac57088310ab61ebc2e485c508ba0ec405f84850e3e0144180804514fe1c2404483ff0b5e10340338ae108ba0ec424285c50b92156c24f83570b061774265826d06a21a141b9804b01721d52033c0c50972056c0be8023096614b406e82c2808b02fc242805100562b8422e8ae507621c7c2e285c916be09f47388e5d031e360464185e30c060cac29886f51c12113413c849b15ba0fbc2e58f290ab61ebc5718edd093e099c7838cf30cb63bac2c180b10b7a384c3168e7d1d26077425b821b1dfe3bc430c82050356019c02b8045050e0e6c24540238ab6090c1f18023027a0b640678752818b05fc28688250d7a1692058cae10dd61074049c089098d01162ad849f0b06014418e8057044a0a1c2e083970722056a015cad715b60fbc57285cb0056024c25185d90e9a011435b87330926067a049c02b15ca0fbc2e58a8315ae156c56d87af006a08ac25686430c9216bc058843913e6024c1a185c90b8a121405f869f0342060c34a824281630fbc57285cb005608ac32485af0f5e12b42ad8ae30b060ad417984a5023e18aa049c70910620c0425a860d032900ae57283ef0b962b5c56d87af02be091421c802b09460112015cad715ca00bc56f8add067e2b6c0c78e1f092e38246c0815f1472221c1838c6f02321a3c19585310dea1a7439683ef0f5e172c12286430b8a172432485af1e0e12b477587091e522a0c418855b1ce2320c2d38485017e19fc02885bd1c261314033802b0162135c3338161018a1f3c3fa81fb03923a6c254871f08de024c72d8edb1cca0fb40c2415f95b62b5c08e818f15ca00bc70f8adf15ba0cfc24b8d0907de172c7948a83106236045718edd093e099c679819102be1c2c14784a30e9a31bc7838e9b1dd601140a18345124222c419586490cee14c42d78a910dea0ad423785bd05161baa0afcad715ca00bc56f8add067e2b6c0c78e1f092e38246c08cf30322320c035832b0a621bd434e872d15c6099c24f8edd07de0a4c2e58f29150620c42ad87af1ce22d7c24280bf00a2057c2a38a330bf63c1c2c2882502fe215c328833d1236126c74d84a90c66396c2d98e7d1d2618e430c84bd04363bfc7758ef082bf121405f805115ae2b940178adf15ba0cfc0c78e1f092e38246c08cf30322320c035832b0a621bd434e872d0b4e2b8c1338edd0b963ca47388f0702be121405f805115ba2b941f785cb005e2b7c54187af0c3a27041f2830d046206dc2f3850d0ca1057e63781470b7a384c033832f1d36057a145cd1b1a3a16dc1b6873f0f420c3c145432f9c122b5c572802f15be2b7419f8adb023a063c70f84971b0233cc0c88c8300d60cac29886f50d3a1cb42d381470b7a131476e8e1300ce00ac0ee8ae304ce127c68483ef0b963ca46aa87af1ce21ae477585af096e0ad410d81cd1dfe0cbc1b78ef089ab056c18a84d483932b744d681c887df2b942e58ae687db014474285d508520fb41f7814902621dc427b46858ab606d40c180dc832b141c3338685032918d631a84608ceb384c033465b99061ce432786b10cb519b631f877e8cb71a6c68445a595c628e439987350b4918ae29d81c286fb012c1be802c89a715dc33a866c805739c4269802b1cf9131673884a1093639f413e8e5b0c5900ae262802b0ad50b9e173856d0cb5167e315859f15e51a7e22f86648cb7196c2ef436f8c32078c1b7463d9c3e2b7c127869e894b02fc31e437186e20f8a199c4a5066500b6025802d020d1a461e183c70879128e49184a289f7385471484fa8403055c04d82008c171cc4305458590561d7217bc3b1090a1a4206dcd6d0b0a35aa06ac01b00320352069c0d301ae0bda06cc0d901b60bda1e8c01100260352161cae101120f44161469f8b661cc4316469589d60ff42a6468f99e6050a1f4c3e915b919b633681cc8d1b078c239468981aa1b7a342c7d10f9d1a0e0bf805e82c3035c06d81608d03118c732467f828e33ca33cc5cf104519ce377856a81cf1d5c0734221849e0882316ce130c5919be375870e8c5b11fc316437d87660d5c1be466b86fa116a1ffcae707fe073c331c93109ad124e4f88ae315ca124c0de81c28cc32b8c16786268b47168c17245bb90b2320a2d6cadb04ca0e546a042218b6616ec2d6415f9dd613140af8e7d04fa127474986330c720882169cad706f6360467982d30195197609c87588cb30d847388e788cab0ef430346538ab61262328c1cf0b5e12ea2f9cadf0ab217ca323c5311a820992224ce13089118f624287048c0b181457045938e5e164a198ce15066118961db8694811b02343b9429f8aca015c244829e837b06f439e8ad88b3f3be45138efa85ef198c2cf8add060a2b7a06ac0d505ee1892253cadf069e129a31dc1430aba33d22f0cd070bc118d61b686e88c5b16cc2d6802b89ca38a200fc02b003d105624f85590676105223dc47b070512e609d84b88c4f2b8c24f83ca89170e4c0ad414382861bc42bf86590689057e72d8ae11dd6122a08ec7a30239))))) (q (q (q (ReplayFast.packedGroup 6 0x2b821cbc27d1ce219cc1ab8639040e1ad420a40d1848a0eca018c03101a1093e70f824f072d035617980d50dc9036631682790c6612dc10d816f040a0edc1e486a881ab035406c83d10c69105673c862f077316d425f821b077205ba203c3b704090ee61028335876e0ee419a856e87ff18e41f7820487f31a641fc83e287eb18e41f7c6a9076d0fb6075822105e61c6a005c21300150f9621b800a87c719bc2f4844687a303541e8829c86eb24541ba853e860b39c413e8397060a0e6a1aac477065e0d521e4c63901d6088417983c8872f387c56f839707361cc42bc43db9aaa14aa1ecc11905860cac679814687670ecc133815e873b0cc43404391872219ec1ce40bb9c3e02ea1e4c3310d0239e21c5cadf0aa60e2c1c1437d8af21bbc371437386e61cc41be430d84fa0e420dcc1bd03720c32140c62905010ee6780875a876f3bfc3ad43b39dc212521d1ce1508fd086e783821a844b1cb4112439d889e089213cc27904490e6e396849a872f113c24d4391889e12720a3c14708f10dfe231856a86fb118c73343738dde399a119c2bd055e207a0d8c1b10465003e00683c7001d0a7e0ef829e86e31bd40ec829e82570ebc095436f91c60ada140c28102b10a1e240828686db005c009817d0ca501d656c817d00ea090a016c02d15b10d5e738827d01d50a0638c828086a32b9c1a8839886ab09f42434351975a073a1a6c9c707450d1e18e8024838f0edc0e343399ce209f4386433584ce3b6a197c27d07110cb60178cf4861f10ac187416599e62b5c7048add03621b7c1bc857702c90c9e6a08cf31aaa055456d8ad70b160cb20c0c18115b50c4e571853b0cc102f66a08cf30286352456b80bd03b60c4a171c2e30d310c4e34c842b1a82182434c830f85ba134a043cae10762165c04383f502b50c363dc8622861739e41e886b4861301341c68286860f1ee442985a083031ef40c042f59132259a165cd0705962b62171c27d05c62b82179cd410aea10a430782e381b619342ff41d58bd2075216cc33d05ce291c21942cb95ae33cc1bd85ea8573157c46c40bb81763992145c4d70b450a2656e888714720c1a0afceff02bd09ae13481a28467387c56f860b03ad085e08c863a820f041c0ad419d95ce2a5c0ce421186e2055a0cec915039d058631c86ef0d52399477f8e790d26057e136832682bb396c03341378112009a096c48500a102c63278345190602c46374107862a0cd2073cc830b4e02f205dc4fb02c1028e0be8511048502162df86310bed01fe212816d0679017e0ce815c808f33cc0a1402b886210d457840238056008c56d81370b962b92022c17f05962092015cad7051600ac15c883115b60a3c2e78ae480572b942ad815f15c600ac56e853b093e0dcc0af8ae315c2165c0af8ae315c200ac56e82ff15ca127c29d8035036a11ac2978625051100ae0228047055a0b2c015804705960ab425c8ae50046057c5718045008e015c165849f025a039a023c04708a20a2a023c15f15c6021414582b900461ebc56d8ae502be0114418804715ca0a2c01182b9124e2b840af8ae315b6130c02287af093e0bcc1ca80570ac220c40da852500be187c0bf84b905c5011e0238adb0422249c5708ae30986127c22e807f027617b420382330b6101fe571856100fd011e145802305722b940af8ae315c2127c02282f3072a249c26180570766187c0838046810b2b8422e808480ff160c2d5404780ae1584038826b07662b8c57082f301ce056c17180af05fa151c03f8046808b01141d88ae0808b01141658ae515b60a2c15c8023124e2b840af8ae3098602fc22e849f0ab602ea022c2f515ca0ae414580230f5e2b6c54b80a30cfa0b6435e855b02be2b8c56f8395124e2b84261845d1166127c418899903a601140bf8825021a045c10b42f595ca0ae414580230f5e2b6c2ad815f15c6249c57084c3017e117424f883100be05fc05d42d985160ae401187af15b60e544938ae102be2b8c261845d15ca127c28682d9008b2b842ad85830089085e2a284190b06129418585208177160c25c85aa8147172c572404786fe2b84571861f02ae02ec023804302b60bf41ed80a3086a10c41e4858d0212085c1d542e385c6006c303412d891a101c09642f3869a0bd2171cae3059e056c03883130a4a0922069ce7901a61ad2161c06b19e50ae657385cb15c909167708244853f387c56f84970e621132145c28b15c22b940118adb0b9604da145c72115c907d674781f484e334442bf426d8c3212f2122c6191de508c673f8e94844b39f425042219cfa3a520f5c1eb090507860f581e08017002c0f0421b9e521112102cf2904e1080e1848ae083a718ac572414b86720a7a02ec14b00b907260a382e28357164c56c419f882a2b9205ec14703a502d605a80bc832b088431e41478286051a083c13b0096041a073c56501cd057e0af8ae4831f09e424e418588ca117c268416195ba382433a415f8b96008c56d813715c2117410183c7042a1c7a09bcae7152e15a208fca490739040635d88550a0d033e306857a8177015c0dd83550175031615c83b880472b942e780228163246c1a3402b891a015c09b402387de2b6c56b883100460a3c572802b15c211741d8871e808b0df4300402380562b84572804508d61c7457283ef0b961ebc0588ad70602) (ReplayFast.packedGroup 6 0xe454b8e711dd62e742d7811d0ba6141c397882d0ce209a46a080c904f6291c519840501b202dc53e80b50b3e289421e853d0966280416a8edb090a12a472d81690ab6028c15885870d0d0366523816d08e22b8c24f85c50a020c5406c84e9082e04cc523841702f6148c121413380b218fc0bd84ef0486121438f855705c20ff40ad81330b1e0ef20b4c1190182320c16182650dea0dc4683815f03960b1c1f186330c7a0e1206cc49f06420ca40bd866d0259017e19f804d15ca214c6c08039152a2a4454b8b9d0b5e2b5c08e85d30a0e1cbc41d882d1a820af441c80c904f631bc08c80c101da036431f855104ca1bd40fb81a510f6220429e871900be2b8c24f8edd18de3a6c6c0802f06da0ad470f815b05d2382434e82a880bf06ac27485d700be19c40b4858883ef174c5718edd10a6141c0648e9b050e0ae206ccae304ce3b7408e8d410ba620e463781190182214c28380c91d3636047388eeb0b5e320c24282c3095207641328e5b0dea0a141438e0905d611343e98d551ada14ac34c80d903ee33ca175c49f10720af4397885305d6127c39788530e96090418a858706510bae12a80430e92197418a8329034505a64e7816885d32b8c2e2853b0c6217240a6862685a3117c24f831d05aa120418182ce85832b8c2cb82ff02a20dda15ccd81023a35042e9883918de0464060855104ca1bd442985070d6618fc397833f1c121514458855f0e320ae401788e105d50ae670f869d0552175c120874904a90aa608c8d41018207840d6849704ce39c4775836d0da20e6c31984b7043605bc10283b70d5218e407585b305ee396a142cd81023a350441c8c6f0232030464185a70586099437a8e5b03b22b8c1338edd057a0dec7388eeb0b5e06941548e09089a0a140968d0703960f8c15c42859a82046406082c303b2099437a8e09089a396c571849f04ce3b747388eeb059e0b5470f8067017a0a1215ccd5501b10aa632f8312850f2b8c24f8839057a14ec22f865f06260bec1b2815b0bb611a41de40ed819200e45ce80b71472221c05a848509520f3407680df05710136026872f15ad093e05f845d01fd065e2d38c83017a0794079c0231a0d035e70f8396809b2b944298a9715222e742d7881d104a097c06482bd15ae20ec416804d0022005c041842d0272197456e80ff032e010c459827b064a09442a283410a8e0aa40d2831f0c4e12142208412809b214c5ce83111906097c63785a7058636042f1832b15ae04746a081d90b5a1bd405e8491104a20ec54a8a91105a147440e86bd0192133c5728039152e39c477585af067a01345ce8853104a0af440e80c904be022406b845d004d035e044833d10a62e7412f8ad7023a209415e881d01922b940ad80d7093e165c167817104ae0a5c03982910486153c2ab846701fe17141d440d7867a0a740448a9704fa214c5ce83111906097c63785a7058636042f1832b15ae04746a081d90b5a1bd405e849119e607dc412882d10760dec15e881d0d7a032426780391ce23bac5718edb016e135c25a850f046e03cc1688e5d058e035c0d2836905820d946aa8e0b0dd218b423083a081af11741ee404d95c2396c25a8ae31dba127c06b82f303e609e46c08c830bc60b0c1958ad70b5a1bd4179826701d607742188ad7090e39e435a804d05a6341c01784b903de387c0e985b8809b0cc405d8e09069e0e34026828681af127c1338d811906178c161832b15ae16b437a8eeb02b60b3c194816705aa341c1c4824f01ad07ce09d8e8502be12e40f9861106d60ba2179c62d05e618f4704848d06110e861ab837d873a077419c843086d32b7413d8a3907410cf64298b9d0622320c12f8c6f0b4e0b0c6c085e306562b5c08e8d4103b216b437a80bd0922207435e84cf15ca00e454b8e710b5e005400d82f7085200546c08c830bc60b0c1958ad70b5a1bd47758ae11cb612d41638ae31dba099c24f82cf056a0b5468380d78c7a0b4c07580bb03ba39e425b848701ad0c960648083085a04e40cb8add116609ec1b44315862a0ad427e83c885e718f4316833b1c110b9e1a2864f05b331bc3b78c82850b018c13c828482bf0b9c20a833c82832b8472d82d90c7a0b1c20340fd9a0e03ac118856d0d6a0ed42bc80fd07b61a62053c37d02bd00e62e58ae4800f029c4d68293110e28e454a8a91173a00e41f4805d008623d413d81450ce216fc42788250282001a019ce710c5e0c94179868c804300cc01043ff8c5a086c07583fe8873172c57244158346291c20a4435832a13942d9443386ae018a142c633050910c625b80d680cb086c03243ff87fe05ba217cadb06aa008c56c839515ad101e319838581d60a1625b863901af086c3548065880e05ba031c5791ce2035a01bc037081610bc0318065032e0a12010c021070910ae373839d0dc21ad2212c3c71236138220ac2e70e2e10cc31b82be85af173c572422d95c614ec17f82d704590d562e78ae486172b8472e86b506a9017e2cd805e84430c2c34c40d781a6035c110430b9aaa17ba110ce711cb62b840758221061615521f6ca4708090f2627781a287132b642ba85ff057e177c00986370346152c0bd849886df23941b740d39cb618b42bc8e5b15c203ac11080d3057d0b562ac82d484630e2432c8230800f1cfc00343978af20e5a1d9ce5b07da)) (q (ReplayFast.packedGroup 6 0x2c6c081d31c1206b424b81c30a6633cc24f8a970b5e0ad41b68e5b0b92121405f855b042600e47388e9b08ea01342cc8c6f008e0d1413286f500ce1a7413c80330022020c04a803d0552104476e8423099213341598256805b387c5708a97090a02fc2d3801b15b2008c6a0800b1b0200e47758b9d15c63b6c0938a7d016a06fc25989f3018a017c54b8075090a02fc56c8b9d0b5e0404306812d0a1a00b426a405f9d36115c34f846506ce2b74704828901ee0f3434b833f110e06b463781fb09a6095424b804701be33cc2ec8c8300bd021e01c84b3093e185203fc3c1078a121405f855b027600c4098818307fa13aa026c2b5043e121405f812d0262052426a809b0a820ccc1c040339cb6019c7048e1f15c2008c6a08e711dd607341f1857900c6355435a86391cf2081c01983b880832b642ad84b1030606d411d401b95ca2d7c00d402183d607840d38d410181006e0108add1c16170c6c0842f1a8233cc0c880c115ae0dec04b82650dea11345ce81f7152a2a44026845f152e01fc06485d3105a147415e8853047e31bc00d8e9b007239c477580d300422b7456b804d00fe2b9435986b70082127c25884af15c6029c3358ae0808301fc35b86b3173a01340108add08be032456b85d3057a214c11f837b19e6025c397842f1a82006c5728d81007216bc02083e305ce1c7c22d80a30696341c1e38ae102b6030c1f3404180fe1adc359863f00422b7470585c31b0210bc6a08cf30322030456b837b012e099437a844d173a07dc54a8a91009a117c54b80c90ba620b428e82bd10a608fc637872f00363a6c57280391ce23bac2d78449010e029c5718edd04ce14ec020803b05820b4470f82a90281034e0cb845b01460d2c2248e5b0da2056c2d982c701d618e410383b90c5e39e435a839d0af2032c70f814b1a0d029e3978039173a135c05a8280810f3a6c5708e5d0b3a0c1406b407f973a214c2838ad680432b5c0108ae510a62e74397853680bf046419581db028e1bd406c866f039203cc6a0402195ae0324572807f15c6127c1338edd067e169c0268e9b10a6360401c8a971ce23bac54a8b9d0b5e1cbc0fb811d047e174c6a08c6f057a20b408c80c1014e2e740fb85d310a608fc637811d1a821cbc0648ae500fe2b8c24f804d1d3600e454b8eeb152a16bc31f805f08ca117c22e843b087e2b84010831d0ab200bc2d881ab09d205ec28b836f0482109c28581050e922384072405f9b0204746a08853047e31bc08c80c1009a01fc571855104ca1bd40ec8b9d0ba60af457282671dba006c74d8039152e3bac04380d30e3e0f1c5b2805f06963824226801f01b214ac6aa40a79906121416184a904ca2b8472d86f5014e2a5c0268ae5019212142548b9d03ee214c11f8c6f023a35042e48e9b00722a542d78d81023203040ec82650dea117c704844d08b2396c570872f06f62b8c2e282671dba214c7388eeb01da2b8c24f8d81005e0b5468381ab071213e40e58317026503b606c8cf301cd029e07a805f03e6007c1a58e1f06e2019c70482c701d618cc31c80bd0d52029a010cd8102320304571855103b2099437a8e09089a099c76e80d90a56355200fc31d0ab2007c01085be81a72a5c0268ae3173a174c15e808703ee20b413d8ae5093e3b7474d80390b5e02242cb802706ee017c16081a5126a0ae2043cae1026e021a03fc04d15ca01fc22e83b10e3d01fe03f872f15ad01fe56b8ae101a603f403f813b009a28e45ce81f714fa2b9454a8a9108e227044de871f0b7e09a434880430ba60eac416867113fe09ec1f6407f816e2e740fb804d15ca214c29b85d3105a09ec07685e701de01fa07ecb9d10a61be2069c0bf016e2b944298b9d0a0e085c02f80e100fd006e5728853173a004c56b8507017e006c06980b701fa0134572845d07621c7a07ecae100be085c077807e81a736041bc8ad719e6025c0c8832b023a350413286f5173a1cbc429825f18de174c41682bd002e004c57285af15c63b74133849f059e05c41b6835f1a0e0dc417383e301a6022412485970a46095c039849881a72e740fb872f009a3a6c4298d8100722a5c7388eeb152a2b8472d81690c7e050203fc18501e9006e6c0837915ae33cc04b8191065604746a082650dea2e740fb8a951522174c416851d03b20af4397804d017e214c12f864d002e004c74d8ae500722a5c7388eeb0b5e2b74705844d01fa2b7402680bf15ca00e42d7801b1c3e1674394835f15c20f1c53e822080372b5c05b804d15ca2a5c3978b9d0b8a17241bc8cf3012e36040c8832b023a35040ec82650dea382c22681f7152a2a442e9882d0a3a214c12f8c6f057a006c00b81671d3600e47388eeb0d3a01fc56e804d017e116a03fcae11cb602d42d9853d04f2065c2bc80d30d6a18e473c8207077218bc03f815f058a083c14885f481fb2b8c76e831304ce0db427182d105fe341c0af8e1f1cb60b9c163869d0b660f8c31980fd0af20582110c4b30879085e2f3805e83ef20ec2e9416d842e0b642f0413395c6099c76e8eeb1c1211341638633096e086c0b78205076e1aa431c80eb0c5a088206cce091c3e39c472d806704f218cc25b821b02de08141db86a90c7203ac171806280bf017c56b40a3810604e407f405f952a017c4de8a91137e0ed44e08c6f009a3a6c57288531b02) (ReplayFast.packedGroup 6 0x173c1f983bf07761d4c56b85070a1a214c038402990aa1ee401b802915ca00cc064859c8053008c0448029007a00dc2b287b900720f1c2008ae4807b15cc2be8078807300041a8839915c612cc2c140378f72215401186bb006602240be8565063a00dc25982c9048601ec13082ab02022b5a01bc31d0f72215401186bb006600a4044817d0aca11b404684f115ca12c425780290f7211b42b28023011205f403c802d0062040456b4033857a0abc4114031854a08e402a402d80ee00b2014c31d004605f42b283af09da12cc04488550f7200041ea808d057a0abc411828f15ca03242ce4025811e0e4c14d40118ba62b5a006c00b15ad00060008adf152e120418e85af00520034204812302a62b92006c5af152e000456f831d00620044012800d02f20e9c5724025952e0f0400085af15be0c7401885f315c9004654b83c1000216bc56f831d006200dc54b83b115c200a400080330b5e004434882df14fa2a0c571816b15ca003456f831d006212042ac8153074e05dc012812300da027420540378be62b92019c00115be0d3c572402995ca00cc2d78a9700022b7c18e8031017e12040088559069e054c0bb82db004a19141d382f709ea2b8404f840f0052056c0d0812100d201b4205869105be2a0c12d40338b5e2a5c0008adf063a00c4572855906be0d3c16d8644802300445724031878a1bb2014cadf091a062412e815a8023173c0008adf069e16bc54b800115be12cc1af82d5063a00440148030802316bc5ce8a9700022974008803314ae2a5456c885315b22b7c259835f0ab20c74240802502b600e456f84b305aa0d7c2ac831d0902103c2d88153087e0ec4570805915b205ec064803d02c6150c2d08825056e109c15e8129006e107c43d8887149e09fc26e403d878a0f042f94039903a150a008c00115be12cc2d78a9705aa0d7c18e801115b200a4018401195ba16bc54b800115be12cc1af855900660c745ce8011000212cc2d78a97173a27cc4f880390b9e00f2008cae3008e01040cf8349037a214c3348010808f000456f8b9d033e00f2008c54310a600442e7825e8023032456e801105a1010656f8add0676056c2408024807b214c2fc4039885e2b7c56e833b06be16c42ac831d09020e0c095838b019206dc10583c1078a172404a865f00a61714146840b056601b403480a5057500ce259800115be16bc01982d515c900ce0008adf063a027c5728559069e05da018cadf063a013c0a9402d80fa095a014c55b096217f200dc0db05ba1522005cd410e860c3c0ea400795b20a4c397826a80032b942e78ad715ca006c56c8a97173a16bc05f84850b92002c044845d0762094c20684a90202000401a82f10b8a001c56c855b002605f40208157038e026c06e854d0a5a090a003c2f7043e00b425c80f9006500065ce8a97090a02fc00584a902020ec42d7840d04a6117400d8ad9011200a4003817d05ee087c02584b9004e02e40bf850d057a209435e810d030600040184007952e39c456e833f00362b640118d411b02084c5ce8485017e002c25481011906180c0ec82650dea3824226827d0b4e0ec42d78253005231bc05e8449073622cc20681cd08ba02242ad8039007a0af407f8027000e087a01ec01b15b2008c6a08d8104262e7454b8485017e002c25481011906180c0ec82650dea38242268add11660cfc1d885af081a094c0e6845d011209f42d3855b007239c463780bd08920e6c01e8ad90972139c02281bd03f900f600382f6806705fc139402d8762103405f831905ed00a656e88b3173a040400d8ad9152216bc08186b1136e18741a982a10e6a1434128823709761b3c1a68ae2800f126457180071cba2b640118d411a12084c641860304ca1bd42d38c6f017a18b41ab8eeb00260db42878cf31db6032c1be400b80362b64570802f1c3e156c68480231a82084c0058d8100722a5c77585af00520f1c1e2845107823a6c3a9808700ea00b42ec85990d661adc6378061008e2b8c76e826504ce074c37a829f19e62b7470480d9068a0cfc34e866f083a0aa2016cad90046350400582131906180c13286f5053e02fc0968eeb00fe01040ad81a1056a00d46aa8edb0a56143c06c40298b8a2d7c00d8ad915c200bc54b8485017e156c6848a95173a16bc01485c516be006c56c8ae1005e2a5c2e48485017e156c01c8b9d0b5e06f42968cf3005a006c56c8cf3032214b40de8b5f15c200bc70f8e5b152e121405f8d09004635041098d81007239c454a8a91173a16bc1b682b5043e00f442a85d90e8e04042cc82e70db21b7415e882d10763a6c22b869f18de09c428e846515ba38240ec826504f6125c37a869d00ce089401980110cba1a5c154804307e23b7405581d0807b06d40dd8485017e156c09684bb026207a404d8210805b2b8c05a802d020206cc09689f30c1a143425c84d5075e05f418d84f30ea6026c2a6402d80722b845ce8ae3016a3b6c70f8a97090a02fc00d8ad900463504109800b1b023bac74d84570d3e119456e8e0905120cfc1e78a39110e06b4637853d04aa125c02380e70c26186c13285e70dea03dc2e880d8805300b424f836d056a070c0e9821f0a8e2b7419f8293007a04043108443025a12ec09884d502fe143405081c108fa010c014852902f60514126403d95c200bc70f80231a82))) (q (q (ReplayFast.packedGroup 6 0x2c066841906da056a005cadd08be14ec0c382fb06da056a001cadb00061ee422a400395b6000c0008454800f13f40a680848007172c003800313420d4457184510759001e56d85cb1342073c16f83990016001c56c8003001a12cc02b400d855e0042005c9a10b960d42003c003134203242e58219039e0d4425982df15c61aec358853b02a2066c22f821f0b7e00ec096815a800726844d18999019233cc0c88ad715ba38242e581cf07320d4416f84b315c63b7400380231a82171406081e10b9e360435d86b1035a320c39c8c6f0b4e0f6405e80e7001a113422484430b9211442258453003e00bc56f8e1f067e15e43398391003606d40de81bb0a4a0ef40018e5b1286002c09f8545057a0acc009821f11f601141e9812f0a6a012c00e832080072b7456b802f15be0cfc2ad82671dd6169c2e28e090d6a08c40ee84b7043605bc10283b70d520164001872a8037382467981910046350406081e1035a1ac435d873918de039c64185a707b200342268add15ae00bc56f833f017a112470f85790ce60e442ad8ae304ce3bac76e89a31332070c11785330ac6006c01386b115c6171416f89a313320324044894300a60e941598043005616fc1b6821e804f396c35a823103ba12dc10d816f040a0edc35480590e5611840aa8d54803f114c22584510b92110c2ad86bb0d622b8c2e282df15ba268c4cc80c915ae2b843028089003e0bf41eb8013038608bc29983a5008616fc09d81390be202a4194401385be06d40de81bb0a4a002c1de82bd043e0114098812f007e012c32a400395be320c0118d4119e62b5c6aa832702aa342423081ef03e207b46b58d6d00360a5400182cd03fd002e57182df08ba02241f0820d004e195400f854700a5001e4d085cb06a20e640e78e09134626644ce8ad90026387c02a8d41009215e40038add00262b7c19f8e1f15ae33cc0c8855d1a0e0f9421b8ad906f626842e583511dba2b8c0e78ae71c12268c4cc899d1a82099424784970b9e360435d86b10dea320c63782d30d3a169c775837f03c6099c1868373065e077425b821b02de08141db86a906720c2c539894306c2151402e848711f223d400d83231aae214c2e9811f0ce1001e70f8add15be0cfc7048ad719e606442ae8d0707ca10dc4ce8999134626840e7839906a22b6402a8d4104ca123c24b80490af2396c5738ae101620dec337800b00ce1a741c88edd0d6a08c40ee8ae30d761ac47758267096e086c0b78205076e1aa402d89a10d7e0e6457386bd039e2b8453c8a7315b22b744d18999133a2b5c40a8813023e001c56c872f022e22040ac810f0346162407840078a8a017447a824b015a09a400381110446022c08582f880b70b4c0f1805988ee100a024cad715b20dec6838cf30d761ac46418c6f0b4e012202acadf15ce2b7456b82d706b20c0435c8a7510a22e5442d880f02e6098c2a2811b022a049406788910df608f421081a90ed21d9c10e401f834a250c26f40138b9e2b642d386b11342172c573835115c6073c16f80c9002626841a88ae307322b9c1338cf30d76320c56b8ad906f6341c6c086b118de07940c8855d086e16b437a82d307463824198837f1dd612241f281ad089a3b740e78add134626644ce8ae11cb62a0c1498a7307220e746a0823103ba12dc10d816f040a0edc354801f19e61aec6418ad715b20dec6838d810d6231bc0f281910aba10dc2d686f505a60e8c704833106fe0e74118872f15ba2b6c6aa81ab10a6174c416811f0712092c243854508ee045c44081d70c1a0b7400d810f0b12186c07183f6803f0d3c56e8ad71c42007c70484770dbe0f446aa8164803f121c7428e87130a064c15380550d41004e22e8489069e007c56d801100260f841bb86c3020d015e35880c908be10b401ecae30696054401e405381460224116805280ab2b7c2ac834680a703ec1d2404f855e016a026cd4101a900e601c83d4808f2b7456f833f1c3e3824738869d0736089413e815c80830de420e809315c100ae17e802b07d500c657387b90062089c26d403d8a760d72018c03115cd00de132837080630004293401795ce1ee4000891b06a1004e572802915b22b5c39788530f7214dc00980c90b39004e1aa80010f7200c457285cb00522b64267803d15c605c401c84b310a6005c009808900221954299853909fe2b5c1ca85070a2a00dc12b80c90ae20a4414b80af08ce1c8a01ec4d712620d42008c2bd002100e616f8597039e198c571403180021ee41ea802915b2022401c8031055e0aac03c403180522b64018872f15ad00c63dc802915b2133c01c808900020f544298825057a01e404680370062053c11b87190daa042412b829880731ee4000835508720e3c267839f125e24c411b87cd0a0609d201bc07300de095a014c02300522b92018c5810afa15c2014c5cb0112158401b80570f7200a415680c90062000416f859707aa073c57184b313e608dc0be84cf0486020456b850d03f100a604485610052015c3dc8001007205f401885910b2a0f542598175048616a428286d30a1a2b5a018c7b90ac205f401882bd055e0632018c05700f202340168321096212bc0188ad70f72143401e88530a0d00f61c380710e6e08ca01cc0370f7200044d0835106da2b8a01bcae5006e03242ce403795ca015c3dc8561069e) (ReplayFast.packedGroup 6 0x36046aa8cf300d6191c01b86f50c7a0154775801115ba382419f85790d6a012c31c82070076005c027806305121ce4026806d1ce1005e05f8e9b098212141b680510d110046001801103a500565728003017e1c92004cc830c05001e56d8007003e0324001872515c9001e570800715b6007c03380010d6e1acc01c400795c200ac637811915b62b940018e9b00ce36040008d5515c63b7410c801f00821adc3598d410182099c02486470a561bd40128035006e0024679801515b62b9400f86b715c21acc004855b15c60db40158c6f0002019c10c8049008235046c08119018200d401b80250c8e1bd46aa852b04ce032425985c90b8a3b74006800700ba00ca00acd090046014c00c8031021e00cc0e98011836a005a003c45f03a6001c0f682428013000c0158c6f15c62b6c0008ae115ca019c00f8049008235046c08119018200d401b80250c8e1bd46aa852b04ce3bac0648edd10aa3a6c56c81f70e5e18fc2e98009001a13a441680111ce201c4039845f002a1a641a5829c806b00946aa8adb008200ac6378ae300022b8457280670432007c06484b316be21546c0802f09022b64683824703ee1cbc2e98009001a0164274882d002239c40118d8118de04646a080c10092191c37a81d91cb612441638d8118de04646a080c10006012432386f51dba396c5708e9b15b6019c0008633009e03ac3168e0908be00d403082df007d004656d80010d16019400889dd035e0bd2012cd81005631bc08c8adb00823504060800315c22b9402486470dea355429585c90b8a2d7c72d8e9b15be388401e802f0902156418e8383004a1a640ca8055009e012c02184610595017656d885500ce000438c86db066d00ce56e8ae1004e000c74d8adb00ce360400081590abe3bac03889dd022622640f38033054e0822024ccf3028500ce56d806700022774089868b113200ca015cadb15ca215403386a7107219e2002c39d0095000e0028ad915ae1cbc0018adb001e173c572400380062b92002c005094e2b92002c00515c900667758edd1c3e2b7c7388e5b032a012413c8e0b00ba013a00ac019002a2b8c17d83128027004c01540118026004201fc013007d003e009800e8073004c01c40018026000201ac013006901ce009814080e3004c06c4033802600ca037c01306a101b6009819c8063004c0184069802602d2016c013005900a60098028804f004c013401f8026007a00ec0130039019e009823480cb004c20d401b8026006a031c0130c81018600981ce80bf2b7c012847b062d00ee2da84bf066a00ea02ec33f0765016e2f0832d00d501660d582bf07122924074404b84620cbc57040479aaa0c9c7048d410dbe0f44023402399e6050c56b83450096008c0d38ad90d320dec2f7404b9a82012a02bcad90e5e180c2dd816c80ab09e433d818e809339c470f863d086609e4024404f8c7209bc76e8ae31dd6099c0274053868a024432740418046010456c404b99e62b5c0a18345009501263198048809f12dc0274049896e0122027c3ef0075012e29583f880930fd401dc03b0026086a023c16503c500ce0008032808b172c1838ae6808710ac05d404186aa0472010c02115b500fe76e8ae315ca3bac133800b096e38241ff403d84ca07642b3403b82de004c102401180222b9a007c00f15cd00e61458ae6800300045734035884a2b9a019c37515cd00c62848ae6805b08ac573402b81ea2b9a014c0b715cd009e2f38ae6803f1764573401d92462b9a00dc9f315cd005e1a1845f006a068433240138b962b92008c1810cad003e3dc88531039002e32f803c800b2b6c22a8ad7001600142e687b90201001622a800b03720014000802300062b5c3dc8855002e04041a8803315c2031c1e3899f125e24c422e808906c6043407d813501660a0c05b803902f6080c03c802d0ab60a940e2400b800a115400087b900160f1c1e183508017114c22a80050b961ee456b80030a1a02fc25c812d090a000410a801706a22b84497893108ba02242e4810d0b9e171429b835b009e214c127855b027a00440bd817d03060a0c0ad8229001e071c005864a8023090c259852d01ba00c2005c2ed02ad001600985cf08a2008c6a08cf303220304641806b04ca360437a81d91aaa14ac56b800308aa1ee428388531a12193c1fc8491017e143425c8ae3025a147c2d385cb1dba002c73880050b962b5c00184550f7202fc28684b9025a121457185c500020d0c1d6853b006a246c17285c9039e12cc16f801105de0bec1ef83cb02d6144c28c8200802305440ad40059c1211240028ae11cba1814020845d0b2e09f421a82c705fa1ba430080eb053a00a40ee84611c3e078c373868108ee11cc19c81f50021004e22a800315ae173c2ec401184da091403240059b02008c6a08cf3190601ac2958ad70f72141c4298d090c9e0fe40c880c104ca1bd4704844915ba22cc19f8e7103b2124442788571dba2b8c000891b005e12ac4d68293039e387c02389cd14e615e457982a3049619cc02e8251146617940c989430c3631bc0658e871cb6018c00281d704ee1a040cc81dd08ee01640fa80d0801702fc56b800308aa143425c87b9025a2b8c000818b093e002c22a87b9093e00040c589d1124e02fc56b80030a1a12e409682590686269456e861709b202641fd83288017)) (q (ReplayFast.packedGroup 3 0xcac32386f51aaa00840ef84911cb638840ca8055001617146a0837b1a0e12241a785a71d3633cc1938043009618e4103803b09820c7402381b10716017a005c04115b5001656d80410022341c00c8007002a2b84572800b1c12360464185e31a82030402b86470dea396c31681d90922015456d8ad90e5e011463780151cb6001c2d38c8300063a6c6c0804f064e0012005cad90e5e2b6c05f80670002117c0168219008a003403084b305be002a00cc01115b6019c000801515c22b9456c802900de005e05f8013005a009c56e88b50309004600a8ae115ca00bc70f80071906178c6a080c10006396c74d8adb00ce) (q (ReplayFast.packedGroup 2 0xc64180050082169c6c0804518de02f2002cd090c9e33ca001c72f1a12193c679400195ca005457080bf15b6019c000800315c6018c10c806100d2006c00e8013004e005c086818501c2129c0078ad88007000c56d8ae5002a2b840028adf005e2b64397804518de17242ac8eeb000e360464185e300b6) (ReplayFast.packedGroup 0 0x57285cf15ae0004572800719062b6c6c08d55008200246a0852b07f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000440000000000800000000000000080000800880000000601000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000440000000000800000000000000080000800880000000601000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000440000000000800000000000000080000800880000000601000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 44, 53, 54, 87, 91, 103, 123, 187, 230, 234, 250] 0x4000440000000000800000000000000080000800880000000601000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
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
    exact (j9.mp hpred)
